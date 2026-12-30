"""Colunas ARRAY: gravação, leitura de fatias e de elementos.

Uso: python3 arrays.py PORTA BANCO   (a saída no RSQL e em um Firebird 5 deve ser igual)
"""
import sys, datetime
from decimal import Decimal
import firebirdsql as fb
from firebirdsql.array import ArrayDimension, encode_slice_elements

c = fb.create_database(host='127.0.0.1', port=int(sys.argv[1]), database=sys.argv[2], user='sysdba', password='masterkey', charset='UTF8')
k = c.cursor()
def go(q, p=()):
    try:
        k.execute(q, p)
        try: r = k.fetchall()
        except Exception as e: r = 'ERRO ' + ' | '.join(str(e).split('\n')) if k.description else 'ok'
        print(q, p or '', '->', r, max(k.rowcount,0))
    except Exception as e: print(q, p or '', '-> ERRO', ' | '.join(str(e).split('\n')))
go('create domain da as integer [0:2]')
go('create table t(id int not null primary key, a integer[1:4], b varchar(6)[2,3], c da, d numeric(9,2)[3], f timestamp[2], g char(3)[-1:1], h double precision[2], i int128[2], j boolean[3], l decfloat(16)[2], m date[2], n varchar(4)[2] character set win1252)')
c.commit()
ts = datetime.datetime(2020, 2, 3, 4, 5, 6)
go('insert into t(id,a,b,c,d,f,g,h,i,j,m) values(?,?,?,?,?,?,?,?,?,?,?)', (1, [1, 2, 3, 4], [['a', 'bb', 'ccc'], ['d', 'é', '']], [7, 8, 9], [Decimal('1.25'), Decimal('-2.50'), Decimal(3)], [ts, ts], ['x', 'yy', 'zzz'], [1.5, -2.25], [10**30, -1], [True, False, True], [datetime.date(2020, 1, 1), datetime.date(1999, 12, 31)]))
go('insert into t(id,a,c) values(?,?,?)', (2, [40, 30, 20, 10], None))
go('insert into t(id,n) values(?,?)', (3, ['ã', 'ç']))
c.commit()
for q in ['select * from t order by id', 'select id, a[1], a[4], a[id] from t order by id', 'select b[1,2], b[2,3], b[2,2] from t where id=1', 'select b[1], b from t where id=1', 'select a[1,1] from t where id=1',
          'select a[0] from t where id=1', 'select a[5] from t where id=2', 'select a[5] from t where id=3', 'select a[null] from t where id=1', "select a['2'], a[1.6] from t where id=1", 'select c[0], c[2], d[2], f[1], g[-1], h[2], i[1], j[2], m[2] from t where id=1',
          'select g[-2] from t where id=1', 'select n[1] from t where id=3', 'select a[1]+a[2]*2 from t where id=1', 'select id from t where a[1]>5', 'select sum(a[2]), max(a[3]) from t', 'select id from t order by a[4]', 'select a[1], count(*) from t group by a[1] order by 1',
          'select id from t where a is null', 'select id from t where a = a', 'select id from t where a <> 1', "select a||'x' from t where id=1", 'select char_length(a) from t where id=1', 'select a from t where id in (1,2) order by a', 'select max(a) from t where id=1', 'select first 1 a, t.* from t order by id',
          'select x.a[2] from t x where x.id=1', 'select (select a from t where id=2) z from rdb$database', 'with c as (select a q from t) select q from c', 'select x.q from (select a q from t where id=1) x', 'select iif(id=1, a[1], a[2]) from t order by id', 'select coalesce(a[1],0) from t order by id', 'select t.a[1], x.a[1] from t left join t x on x.id=t.id+1 order by t.id']:
    go(q)
go('insert into t(id,a) select 10, a from t where id=1'); go('update t set a=(select a from t x where x.id=2) where id=10'); go('select id, a, a[1] from t where id=10')
go('update t set c=a where id=1'); go('update t set a=null where id=10 returning a'); go('update t set a=? where id=10 returning a, a[2]', ([5, 6, 7, 8],)); go('delete from t where id=2 returning a')
go('create view v as select id, a, a[2]+0 a2 from t'); go('create view v1(id, z) as select id, a from t'); c.commit(); go('select * from v order by id'); go('select z, z[3] from v1 where id=1')
go('insert into v1(id,z) values(?,?)', (11, [1, 1, 2, 2])); go('select a from t where id=11')
go('execute block returns(x int, y varchar(6)) as begin for select a[2], b[1,1] from t where id=1 into x, y do suspend; end')
go('execute block as begin insert into t(id, a) select 20, a from t where id=1; end'); go('select a from t where id=20')
go('alter table t add z integer[1:2,1:2]'); c.commit(); go('update t set z=? where id=1', ([[1, 2], [3, 4]],)); go('select z, z[2,1] from t where id=1'); go('alter table t drop a'); go('select a from t order by id'); c.rollback()
go('create table u(a integer[3], b computed by (a[1]*2), check(a[2]>0))'); go('create table w(a integer[3] not null)'); c.commit()
go('insert into u(a) values(?)', ([1, 2, 3],)); go('insert into u(a) values(?)', ([1, 0, 3],)); go('select * from u'); go('insert into w values(null)'); go('insert into w values(?)', ([1, 2, 3],))
c.commit()
# Fatias parciais, sobre um array novo e sobre um já lido, e descrições fora dos limites.
import struct
from firebirdsql.wireprotocol import Packer
def sdl(lo, hi, table=b'T', field=b'A'):
    return bytes([1, 6, 1, 8, 0, 2, len(table)]) + table + bytes([4, len(field)]) + field + bytes([34, 0, 9, lo & 255, 9, hi & 255, 36, 1, 8, 0, 1, 7, 0, 255])
def put(id, lo, hi, vals, **kw):
    p = Packer(); p.pack_int(59); p.pack_int(c._transaction.trans_handle); p.buf += id; p.pack_int(4 * len(vals)); p.pack_bytes(sdl(lo, hi, **kw)); p.pack_bytes(b''); p.pack_int(4 * len(vals))
    c.sock.send(p.get_buffer() + b''.join(struct.pack('!i', v) for v in vals))
    return c._op_response()[1]
def get(id, lo, hi, size, **kw):
    p = Packer(); p.pack_int(58); p.pack_int(c._transaction.trans_handle); p.buf += id; p.pack_int(size); p.pack_bytes(sdl(lo, hi, **kw)); p.pack_bytes(b''); p.pack_bytes(b'')
    c.sock.send(p.get_buffer())
    op = struct.unpack('!i', c._recv_channel(4))[0]
    if op != 60: return c._parse_op_response()
    n, _ = struct.unpack('!ii', c._recv_channel(8))
    return n, struct.unpack('!%di' % (n // 4), c._recv_channel(n))
def tent(*a, **kw):
    f, *a = a
    try: r = f(*a, **kw)
    except Exception as e: r = 'ERRO ' + ' | '.join(str(e).split('\n'))
    print(f.__name__, a[1:], kw, '->', r if f is get or isinstance(r, str) else 'ok')
    return r
Z = bytes(8)
def raw(q, p=()):
    # Entrega o identificador, em vez do conteúdo.
    c._op_get_slice = lambda tx, id, meta: id
    k.execute(q, p); r = [bytes(x[0]) for x in k.fetchall()]
    del c._op_get_slice
    return r
go('create table s(a integer[4])'); c.commit()
go('insert into s values(?)', ([1, 2, 3, 4],))
i, = raw('select a from s')
kw = {'table': b'S'}
tent(get, i, 1, 4, 16, **kw); tent(get, i, 3, 4, 8, **kw); tent(get, i, 1, 4, 8, **kw); tent(get, i, 1, 4, 100, **kw); tent(get, i, 1, 5, 20, **kw); tent(get, i, 4, 3, 16, **kw)
tent(put, Z, 2, 3, [7, 8], **kw); tent(put, i, 4, 4, [9], **kw); tent(get, i, 1, 4, 16, **kw)
tent(put, Z, 4, 5, [1, 2], **kw); tent(put, Z, 1, 4, [1, 2], **kw); tent(put, Z, 1, 2, [1, 2, 3], **kw)
tent(get, struct.pack('!Q', 12345678), 1, 4, 16, **kw); tent(get, i, 1, 4, 16, table=b'NADA'); tent(put, Z, 1, 4, [1, 2, 3, 4], table=b'NADA'); tent(put, Z, 1, 4, [1, 2, 3, 4], field=b'ID'); tent(put, Z, 1, 4, [1, 2, 3, 4], field=b'XX')
c.close()
