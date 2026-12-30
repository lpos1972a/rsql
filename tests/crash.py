"""Mata o servidor durante gravações concorrentes e confere que nenhum commit confirmado se perdeu.

Uso: python3 crash.py CAMINHO_DO_RSQLD   (requer o pacote firebirdsql)
"""
import os, random, signal, subprocess, sys, tempfile, threading, time
import firebirdsql as fb

exe, port = sys.argv[1], int(os.environ.get('PORTA', 3066))
data = tempfile.mkdtemp(prefix='rsql-crash-')
env = dict(os.environ, RSQL_PASSWORD='masterkey')
def start():
    p = subprocess.Popen([exe, '--data', data, '--port', str(port)] + os.environ.get('ARGS', '').split(), env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for _ in range(100):
        try:
            conn().close(); return p
        except (ConnectionRefusedError, fb.Error) as e:
            if isinstance(e, fb.Error): return p
            time.sleep(.05)
    raise SystemExit('o servidor não subiu')
def conn(): return fb.connect(host='127.0.0.1', port=port, database='c.fdb', user='sysdba', password='masterkey')
p = start()
c = fb.create_database(host='127.0.0.1', port=port, database='c.fdb', user='sysdba', password='masterkey')
k = c.cursor()
k.execute('create table conta(id int not null primary key, saldo int not null)')
k.execute('create table mov(w int not null, n int not null, de int references conta, para int references conta, constraint u unique(w, n))')
k.execute('create sequence s'); c.commit()
for i in range(20): k.execute('insert into conta values(?, 1000)', (i,))
c.commit(); c.close()
acked, sent, total = [0] * 4, [0] * 4, 0
def work(w):
    try:
        c = conn(); k = c.cursor()
        while True:
            n = sent[w] + 1
            a, b = random.sample(range(20), 2)
            try:
                k.execute('insert into mov values(?,?,?,?)', (w, n, a, b))
                k.execute('update conta set saldo=saldo-1 where id=?', (a,)); k.execute('update conta set saldo=saldo+1 where id=?', (b,))
                sent[w] = n
                c.commit(); acked[w] = n
            except fb.OperationalError as e:
                # Se a conexão caiu no commit, não há como saber se ele valeu: `sent` fica.
                if 'deadlock' not in str(e) and 'conflict' not in str(e): raise
                sent[w] = acked[w]; c.rollback()
    except Exception: pass
try:
    for rodada in range(int(os.environ.get('RODADAS', 6))):
        ts = [threading.Thread(target=work, args=(w,)) for w in range(4)]
        for t in ts: t.start()
        time.sleep(random.uniform(.5, 1.5))
        p.send_signal(signal.SIGKILL); p.wait()
        for t in ts: t.join()
        p = start(); c = conn(); k = c.cursor()
        k.execute('select sum(saldo), count(*) from conta'); assert k.fetchone() == (20000, 20), 'transação pela metade'
        for w in range(4):
            k.execute('select count(*), coalesce(max(n),0) from mov where w=?', (w,)); q, m = k.fetchone()
            assert m in (acked[w], sent[w]) and q == m, ('commit perdido', w, q, m, acked[w], sent[w])
            acked[w] = sent[w] = m
        k.execute('select count(*) from mov m where not exists(select 1 from conta where id=m.de)'); assert k.fetchone()[0] == 0
        k.execute('select c.id from conta c where saldo <> 1000 - (select count(*) from mov where de=c.id) + (select count(*) from mov where para=c.id)'); assert not k.fetchall(), 'saldo divergente'
        c.close(); print('rodada', rodada + 1, 'ok,', sum(acked), 'transações', flush=True)
finally:
    p.kill()
print('nenhuma perda')
