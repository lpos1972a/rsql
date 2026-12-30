"""Gravações, leituras, índices criados e apagados e checkpoints ao mesmo tempo, com pouco cache.

Uso: python3 stress.py PORTA [SEGUNDOS]   (servidor já iniciado, de preferência com --cache 16)
"""
import random, sys, threading, time
import firebirdsql as fb

port, secs = int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 25
kw = dict(host='127.0.0.1', port=port, database='stress%d.fdb' % random.randrange(10**9), user='sysdba', password='masterkey')
c = fb.create_database(**kw); k = c.cursor()
k.execute('create table t(id int not null primary key, g int not null, v int not null, s varchar(200))'); c.commit()
N = 8000
k.execute("execute block as declare i int=0; begin while (i<%d) do begin insert into t values(:i, mod(:i,40), 100, lpad('',200,'a'||:i)); i=i+1; end end" % N); c.commit()
end, errors, done = time.time() + secs, [], [0] * 5

def guard(f):
    def run(i):
        try: f(i, fb.connect(**kw))
        except Exception as e: errors.append((f.__name__, repr(e)))
    return run
@guard
def write(i, c):
    k = c.cursor()
    while time.time() < end:
        a, b = random.sample(range(40), 2)
        try:
            # Move uma unidade por linha entre dois grupos: a soma nunca muda.
            k.execute("update t set v=v-1, s=lpad('',200,'b'||v) where g=?", (a,))
            k.execute('update t set v=v+1 where g=?', (b,)); c.commit(); done[i] += 1
        except fb.Error as e:
            if 'deadlock' not in str(e) and 'conflict' not in str(e): raise
            c.rollback()
@guard
def index(i, c):
    k = c.cursor()
    while time.time() < end:
        k.execute('create index tg on t(g)'); c.commit()
        k.execute('select count(*) from t where g=7'); assert k.fetchone()[0] == N // 40; c.commit()
        k.execute('drop index tg'); c.commit(); done[i] += 1
@guard
def read(i, c):
    k = c.cursor()
    while time.time() < end:
        k.execute('select sum(v), count(*), count(distinct id) from t'); r = k.fetchone(); assert r == (100 * N, N, N), r
        g = random.randrange(40)
        k.execute('select count(*) from t where g=?', (g,)); r = k.fetchone(); assert r[0] == N // 40, ('grupo', g, r)
        x = random.randrange(N)
        k.execute('select id from t where id=?', (x,)); assert k.fetchall() == [(x,)]; c.commit(); done[i] += 1
ts = [threading.Thread(target=f, args=(i,), daemon=True) for i, f in enumerate([write, write, write, index, read])]
for t in ts: t.start()
for t in ts: t.join(secs + 30)
if any(t.is_alive() for t in ts): errors.append('travou')
k.execute('select sum(v), count(*) from t'); r = k.fetchone()
if r != (100 * N, N): errors.append(('final', r))
print('gravações', sum(done[:3]), 'índices', done[3], 'leituras', done[4], 'erros', errors or 'nenhum')
sys.exit(bool(errors))
