"""Cenários com várias conexões, para comparar o RSQL com um Firebird 5 real.

Uso: python3 sessions.py PORTA CAMINHO_DO_BANCO   (requer o pacote firebirdsql)
Cada passo imprime o resultado ou o código de erro; as saídas dos dois servidores devem ser iguais.
"""
import sys, threading, time
import firebirdsql as fb
from firebirdsql.consts import *

port, path = int(sys.argv[1]), sys.argv[2]
def conn(**k):
    return fb.connect(host='127.0.0.1', port=port, database=path, user=k.pop('user', 'sysdba'), password=k.pop('password', 'masterkey'), charset='UTF8', **k)
def tpb(*items):
    return bytes([isc_tpb_version3, *items])
SNAP, RC, RCNV = (isc_tpb_concurrency,), (isc_tpb_read_committed, isc_tpb_rec_version), (isc_tpb_read_committed, isc_tpb_no_rec_version)
RCC, SER = (isc_tpb_read_committed, 22), (isc_tpb_consistency,)
NW, W, WR, RD = isc_tpb_nowait, isc_tpb_wait, isc_tpb_write, isc_tpb_read

from firebirdsql.fbcore import Transaction
Transaction.transaction_parameter_block = list(Transaction.transaction_parameter_block)

class C:
    def __init__(s, name, *t, **k):
        s.name, s.c, s.t = name, conn(**k), None
        s.begin(*t)
    def begin(s, *t):
        if t:
            Transaction.transaction_parameter_block.append(tpb(*t))
            s.c.set_isolation_level(len(Transaction.transaction_parameter_block) - 1)
        s.c.begin()
    def q(s, sql, *p):
        cur = s.c.cursor()
        try:
            cur.execute(sql, p)
            r = cur.fetchall() if cur.description else 'ok'
        except Exception as e:
            r = 'ERRO %s %s' % (type(e).__name__, ' | '.join(str(e).splitlines()))
            import re
            r = re.sub(r'(transaction number is|concurrent transaction number is) \d+', r'\1 N', r)
        print('%s: %s -> %s' % (s.name, sql, r), flush=True)
    def commit(s): s.c.commit(); s.c.begin()
    def rollback(s): s.c.rollback(); s.c.begin()

setup = fb.create_database(host='127.0.0.1', port=port, database=path, user='sysdba', password='masterkey', charset='UTF8')
cur = setup.cursor()
for s in ['create table t(id int not null primary key, v int)', 'create table f(id int not null primary key, t int references t(id))', 'create sequence g',
          'create table lg(m varchar(60))', 'create global temporary table gd(a int)', 'create global temporary table gp(a int) on commit preserve rows']:
    cur.execute(s)
setup.commit()
for i in range(5): cur.execute('insert into t values(%d,%d)' % (i, i * 10))
setup.commit()

def head(s): print('\n# ' + s, flush=True)
sel = 'select id, v from t order by id'
head('visibilidade')
a, b, r, n = C('a', *SNAP, WR, NW), C('b', *SNAP, WR, NW), C('r', *RC, WR, NW), C('n', *RCNV, WR, NW)
b.q(sel)
a.q('update t set v=v+1 where id=1'); a.q('insert into t values(9,9)'); a.q('delete from t where id=0')
b.q(sel); r.q(sel); n.q(sel); a.q(sel)
b.q('update t set v=0 where id=1'); r.q('update t set v=0 where id=1')
r.q('insert into t values(9,1)')
a.commit()
b.q(sel); r.q(sel); n.q(sel)
b.q('update t set v=0 where id=1'); r.q('update t set v=v+100 where id=1'); b.q('insert into t values(9,1)'); r.q('insert into t values(9,1)')
r.commit(); b.rollback(); b.q(sel); n.commit()
head('chaves estrangeiras')
a.q('insert into f values(1,3)'); b.q('delete from t where id=3'); b.q('update t set v=5 where id=3'); b.rollback(); a.commit(); b.rollback(); b.q('delete from t where id=3'); b.rollback()
b.q('delete from t where id=4'); a.rollback(); a.q('insert into f values(2,4)'); b.commit(); a.q('insert into f values(2,4)'); a.rollback()
head('espera')
w = C('w', *RC, WR, W)
a.q('update t set v=1 where id=2')
th = threading.Thread(target=lambda: w.q('update t set v=v+1 where id=2')); th.start(); time.sleep(.4); print('esperando', th.is_alive()); a.commit(); th.join(10); w.q(sel); w.commit()
ws = C('ws', *SNAP, WR, W)
ws.q('select count(*) from t'); a.rollback(); a.q('update t set v=2 where id=2')
th = threading.Thread(target=lambda: ws.q('update t set v=v+1 where id=2')); th.start(); time.sleep(.4); a.commit(); th.join(10); ws.rollback()
a.q('update t set v=3 where id=2')
th = threading.Thread(target=lambda: ws.q('update t set v=v+1 where id=2')); th.start(); time.sleep(.4); a.rollback(); th.join(10); ws.q(sel); ws.rollback()
head('deadlock')
a2 = C('a2', *SNAP, WR, W)
a2.q('update t set v=1 where id=1'); ws.rollback(); ws.q('update t set v=1 where id=2')
def f1():
    a2.q('update t set v=1 where id=2'); a2.rollback()
th = threading.Thread(target=f1); th.start(); time.sleep(.5)
import io, contextlib
o = io.StringIO()
with contextlib.redirect_stdout(o):
    ws.q('update t set v=1 where id=1'); ws.rollback(); th.join(20)
print('deadlocks:', o.getvalue().count('deadlock') >= 1, 'vivo:', th.is_alive())
head('lock timeout')
lt = C('lt', *RC, WR, W, isc_tpb_lock_timeout, 4, 1, 0, 0, 0)
a.q('update t set v=77 where id=1'); t0 = time.time(); lt.q('update t set v=78 where id=1'); print('1 s:', .8 < time.time() - t0 < 2.5); a.rollback(); lt.q('update t set v=78 where id=1'); lt.rollback()
head('with lock')
a.q('select id from t where id=1 with lock'); b.rollback(); b.q('update t set v=1 where id=1'); b.q('select id from t where id<3 order by id with lock skip locked'); b.q('select id from t where id=1 with lock'); a.rollback(); b.rollback()
head('somente leitura')
ro = C('ro', *SNAP, RD, NW)
ro.q('insert into t values(50,1)'); ro.q('insert into gd values(1)'); ro.q('select count(*) from t'); ro.q('select next value for g from rdb$database'); ro.rollback()
head('sequencia sem transacao')
a.q('select next value for g from rdb$database'); a.rollback(); a.q('select next value for g from rdb$database'); b.q('select gen_id(g,0) from rdb$database'); a.rollback()
head('savepoints')
a.q('insert into t values(100,1)'); a.q('savepoint s1'); a.q('insert into t values(101,1)'); a.q('savepoint s2'); a.q('delete from t'); a.q('rollback to s2'); a.q('select count(*) from t'); a.q('rollback to savepoint s1'); a.q('select count(*) from t where id>99'); a.q('release savepoint s1'); a.q('rollback to s1'); a.rollback()
head('temporarias')
a.q('insert into gd values(1)'); a.q('insert into gp values(1)'); a.q('select * from gd'); b.q('select * from gp'); a.commit(); a.q('select * from gd'); a.q('select * from gp'); a.commit()
head('transacao autonoma')
a.q("execute block as begin in autonomous transaction do insert into lg values('auto'); insert into lg values('normal'); end"); a.rollback(); a.q('select m from lg'); a.commit()
head('erro desfaz so a instrucao')
a.q('insert into t values(200,1)'); a.q('insert into t select id+199, v from t where id<3 order by id desc'); a.q('select count(*) from t where id>=199'); a.rollback()
head('consistencia por instrucao')
rc = C('rc', *RCC, WR, W)
rc.q('update t set v=v+1'); rc.q('select count(*) from t'); rc.rollback()
head('ddl e outras conexoes')
a.q('create table novo(x int)'); b.q('select * from novo'); a.commit(); b.q('select * from novo'); b.rollback(); b.q('select * from novo')
a.q('alter table novo add y int default 5 not null'); a.commit(); b.rollback(); b.q('insert into novo(x) values(1)'); b.q('select * from novo'); b.commit()
a.rollback(); a.q('select y, x from novo')
head('monitoramento')
a.q("select count(*) from mon$attachments where mon$user='SYSDBA' and mon$system_flag=0"); a.q('select mon$isolation_mode, mon$lock_timeout, mon$read_only from mon$transactions where mon$transaction_id=current_transaction')
head('fim')
for x in (a, b, r, n, w, ws, a2, lt, ro, rc): x.c.rollback(); x.c.close()
setup.close()
