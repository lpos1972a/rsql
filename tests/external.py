"""EXECUTE STATEMENT ... ON EXTERNAL com várias conexões ao mesmo tempo.
Uso: external.py PORTA BANCO [PORTA_EXTERNA BANCO_EXTERNO] (senha em ISC_PASSWORD, padrão masterkey)"""
import os, sys, threading, time
import firebirdsql as fb

port, db = int(sys.argv[1]), sys.argv[2]
xport, xdb = (int(sys.argv[3]), sys.argv[4]) if len(sys.argv) > 4 else (port, db + '_x')
pw = os.environ.get('ISC_PASSWORD', 'masterkey')
con = lambda p, d, f=fb.connect: f(host='127.0.0.1', port=p, database=d, user='sysdba', password=pw, charset='UTF8')
to = f"on external '127.0.0.1/{xport}:{xdb}' as user 'sysdba' password '{pw}'"
N, M = 8, 25

a, x = con(port, db, fb.create_database), con(xport, xdb, fb.create_database)
for c, sql in [(a, 'create table t (id int primary key, v int)'), (x, 'create table t (id int primary key, v int)'), (x, 'create table conta (n int)')]:
    c.cursor().execute(sql); c.commit()
x.cursor().execute('insert into conta values (0)'); x.commit()
errs = []

def work(k):
    """Grava nos dois bancos e desfaz um terço das transações."""
    try:
        c = con(port, db)
        for i in range(M):
            cur, id = c.cursor(), k * 1000 + i
            cur.execute(f"execute block as begin insert into t values ({id}, 1); execute statement ('insert into t values (?, ?)') ({id}, 1) {to}; end")
            c.rollback() if i % 3 == 0 else c.commit()
            # Atualiza a mesma linha em todas as conexões: uma espera pela outra.
            cur.execute(f"execute block as begin execute statement 'update conta set n = n + 1' with autonomous transaction {to}; end")
            c.commit()
        c.close()
    except Exception as e:
        errs.append(repr(e))

ts = [threading.Thread(target=work, args=(k,)) for k in range(N)]
[t.start() for t in ts]; [t.join() for t in ts]
ids = []
for c in (a, x):
    c.commit(); cur = c.cursor(); cur.execute('select id from t order by id'); ids.append([r[0] for r in cur.fetchall()])
cur.execute('select n from conta'); n = cur.fetchone()[0]
print('erros:', errs[:3])
print('mesmas linhas nos dois bancos:', ids[0] == ids[1], len(ids[0]) == N * sum(i % 3 > 0 for i in range(M)))
print('contador:', n == N * M)

# Um cursor externo interrompido devolve a conexão ao servidor.
cur = a.cursor()
cur.execute(f"execute block returns (i int) as declare j int; begin for execute statement 'select a.id from t a, t b, t c' {to} into i do suspend; end")
cur.fetchone(); a.rollback()
for c in (a, x):
    c.close()
for _ in range(50):
    x = con(xport, xdb); cur = x.cursor()
    cur.execute('select count(*) from mon$attachments where mon$system_flag = 0'); n = cur.fetchone()[0]
    if n == 1: break
    x.close(); time.sleep(0.1)
print('conexões que sobraram:', n - 1)
x.drop_database() if hasattr(x, 'drop_database') else x.close()
sys.exit(0 if not errs and ids[0] == ids[1] and n == 1 else 1)
