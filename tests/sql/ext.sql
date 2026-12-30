create table r(id integer not null primary key, nome varchar(20), val numeric(9,2), b blob sub_type text, q integer);
create sequence sg;
commit;
grant all on r to public;
commit;
create database '&EXT' user 'sysdba' password 'masterkey' default character set utf8;
create table r(id integer not null primary key, nome varchar(20), val numeric(9,2), b blob sub_type text, d date, ts timestamp, bo boolean, f double precision, i int128, df decfloat(34), c char(5));
create exception ex1 'falhou @1';
create role papel;
set term ^;
create procedure sp(n integer) returns (x integer, y varchar(10)) as begin x=1; while (x<=n) do begin y='v'||x; suspend; x=x+1; end end^
create procedure er as begin exception ex1 using ('aqui'); end^
create procedure upd(n integer) returns (z integer) as begin update r set val=val+1 where id=:n; z=row_count; end^
set term ;^
insert into r values(1,'um',1.5,'texto um',date '2020-1-2',timestamp '2020-1-2 3:4:5.678',true,1.25,170141183460469231731687303715884105727,1.23456789,'ab');
insert into r(id,nome,val) values(2,'dois',-2.5);
insert into r(id,nome,val,b) values(3,'três',null,null);
grant all on r to public;
grant select on r to role papel;
commit;
connect '&DB' user 'sysdba' password 'masterkey';
set term ^;
execute block returns(x integer) as begin execute statement 'select 1 from rdb$database' on external '&EXT' as user 'sysdba' password 'masterkey' into x; suspend; end^
execute block returns(x integer, y varchar(20), z numeric(9,2), b blob sub_type text) as begin for execute statement 'select id, nome, val, b from r order by id' on external data source '&EXT' as user 'sysdba' password 'masterkey' into x,y,z,b do suspend; end^
execute block returns(d date, ts timestamp, bo boolean, f double precision, i int128, df decfloat(34), c char(5), id integer) as begin for execute statement 'select d,ts,bo,f,i,df,c,id from r order by id' on external '&EXT' as user 'sysdba' password 'masterkey' into d,ts,bo,f,i,df,c,id do suspend; end^
execute block returns(y varchar(20)) as declare n integer = 2; begin execute statement ('select nome from r where id=?') (:n) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; execute statement ('select nome from r where id=:p or id=:p+:k') (p := n, k := 0) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement ('insert into r(id,nome,val,b,bo,ts) values(?,?,?,?,?,?)') (10,'dez',10.55,'um blob','true','2021-05-06 7:8:9') on external '&EXT' as user 'sysdba' password 'masterkey'; y=row_count; suspend; end^
execute block returns(y integer) as begin execute statement 'select count(*) from r' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
rollback^
execute block returns(y integer) as begin execute statement 'select count(*) from r' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block as begin execute statement 'insert into r(id) values(11)' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
commit^
execute block returns(y integer) as begin execute statement 'select count(*) from r' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block as begin execute statement 'insert into r(id) values(12)' with autonomous transaction on external '&EXT' as user 'sysdba' password 'masterkey'; end^
rollback^
execute block returns(y integer) as begin execute statement 'select count(*) from r' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select foo from r' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select id from r' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select id, nome from r where id=1' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin y=5; execute statement 'select id from r where id=99' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select nome from r where id=1' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external '&EXT' as user 'sysdba' password 'errada' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external '127.0.0.1/9:x' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external 'Foo::x' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external 'Firebird::&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block as begin execute statement 'execute procedure er' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block returns(g integer, s char(5), c integer) as begin execute statement 'execute procedure er' on external '&EXT' as user 'sysdba' password 'masterkey'; when any do begin g=gdscode; s=sqlstate; c=sqlcode; suspend; end end^
execute block as begin execute statement 'insert into r(id) values(1)' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block returns(g integer, s char(5), c integer) as begin execute statement 'insert into r(id) values(1)' on external '&EXT' as user 'sysdba' password 'masterkey'; when gdscode unique_key_violation do begin g=1; suspend; end when any do begin g=gdscode; s=sqlstate; c=sqlcode; suspend; end end^
execute block returns(y integer) as begin execute statement 'execute procedure upd(1)' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer,z varchar(10)) as begin for execute statement 'select x,y from sp(3)' on external '&EXT' as user 'sysdba' password 'masterkey' into y,z do suspend; end^
execute block returns(y integer) as begin execute statement 'update r set nome=''x'' where id=2 returning id' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' on external '&EXT' as user 'sysdba' password 'masterkey' role 'papel' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' on external '&EXT' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' on external '&DB' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' on external '' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' as user 'sysdba' password 'masterkey' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' as user 'sysdba' password 'zzz' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' as user 'ninguem' password 'zzz' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' as user 'sysdba' into y, z; suspend; end^
execute block returns(y varchar(30), z varchar(30)) as begin execute statement 'select current_user, current_role from rdb$database' with caller privileges into y, z; suspend; end^
execute block as begin execute statement 'commit' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block as begin execute statement 'savepoint a' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block as begin execute statement 'create table n1(a integer)' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
commit^
execute block returns(y integer) as begin execute statement ('select 1 from n1 where a=?')(1,2) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement ('select id from r where id=:a')(b:=1) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement ('select id from r where id=:a')(a:=1,b:=1) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement ('select id from r where id=:a')(a:=1,excess b:=1) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement ('select id from r where id=:a and '':a'' <> :"A" /* :c */')(a:=1) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement null on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external null as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external '&EXT' on external 'x' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select 1 from rdb$database' on external '&EXT' with autonomous transaction as user 'sysdba' role 'papel' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as begin execute statement 'select a from n1' on external '&EXT' with common transaction with common transaction as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y integer) as declare c cursor for (select 1 a from rdb$database); begin for execute statement 'select id from r order by id' on external '&EXT' as user 'sysdba' password 'masterkey' into y do begin if (y=2) then execute statement ('select val from r where id=?')(y) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; if (y=10) then leave; end end^
execute block returns(y integer) as begin insert into r(id) values(1); execute statement 'insert into r(id) values(50)' on external '&EXT' as user 'sysdba' password 'masterkey'; begin execute statement 'insert into r(id) values(50)' on external '&EXT' as user 'sysdba' password 'masterkey'; when any do y=1; end suspend; end^
commit^
execute block returns(y integer) as begin execute statement 'select count(*) from r where id=50' on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
create procedure px returns(n integer) as begin for execute statement 'select id from r' on external '&EXT' as user 'sysdba' password 'masterkey' into n do suspend; end^
commit^
select count(*) from px^
set term ;^
drop procedure px;
commit;
set term ^;
connect '&EXT' user 'sysdba' password 'masterkey'^
drop database^
connect '&DB' user 'sysdba' password 'masterkey'^
set term ;^
