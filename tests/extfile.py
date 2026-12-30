"""Tabelas externas com várias conexões gravando ao mesmo tempo.
Uso: extfile.py PORTA BANCO (servidor com --external-dir; senha em ISC_PASSWORD, padrão masterkey)"""
import os, sys, threading, time
import firebirdsql as fb

port, db = int(sys.argv[1]), sys.argv[2]
pw = os.environ.get('ISC_PASSWORD', 'masterkey')
con = lambda f=fb.connect: f(host='127.0.0.1', port=port, database=db, user='sysdba', password=pw, charset='UTF8')
a = con(fb.create_database); cur = a.cursor()
name = f'carga_{os.getpid()}.dat'
cur.execute(f"create table x external '{name}' (id integer, k smallint, v varchar(20), n numeric(18,2))"); a.commit()
N, M, errs = 6, 2000, []

def work(k):
    try:
        c = con(); q = c.cursor()
        q.execute(f"execute block as declare i int = 0; begin while (i < {M}) do begin i = i + 1; insert into x values (:i, {k}, 'linha ' || :i, :i / 4.00); end end")
        c.rollback(); c.close()  # não há o que desfazer em um arquivo externo
    except Exception as e:
        errs.append(repr(e))

ts = [threading.Thread(target=work, args=(k,)) for k in range(N)]
[t.start() for t in ts]; [t.join() for t in ts]
cur.execute("select count(*), count(distinct k * 100000 + id), sum(iif(v = 'linha ' || id and n = id / 4.00, 1, 0)) from x")
r = cur.fetchone(); ok = not errs and tuple(r) == (N * M,) * 3
print('erros:', errs[:3]); print('registros inteiros:', ok, r)
t = time.time()
cur.execute("execute block as declare i int = 0; begin while (i < 300000) do begin i = i + 1; insert into x values (:i, 99, 'abc', 1); end end")
t1 = time.time(); cur.execute('select count(*), sum(id) from x where k = 99'); r = cur.fetchone()
ok = ok and tuple(r) == (300000, 300000 * 300001 // 2)
print(f'300 mil registros: gravação {t1 - t:.1f} s, leitura {time.time() - t1:.1f} s', r)
cur.execute('insert into x select id, 98, v, n from x where k = 0'); a.commit()
cur.execute('select count(*) from x where k = 98'); r = cur.fetchone()[0]
print('copiar da própria tabela termina:', r == M); a.commit()
cur.execute('drop table x'); a.commit(); a.close()
sys.exit(0 if ok and r == M else 1)
