create or alter user ana password 'a1' firstname 'Ana';
create or alter user beto password 'b1';
commit;
create table t(id int, v int, s varchar(10)); create table u(id int);
set term ^;
create procedure p returns(n int) as begin select count(*) from t into n; suspend; end^
set term ;^
create sequence g; create role leitor; create role chefe;
create view vt as select id from t;
insert into t values(1,2,'x'); commit;
grant select on t to role leitor; grant leitor to ana; grant insert, update(v) on t to user beto; grant execute on procedure p to ana; grant select on table t to procedure p;
grant select on vt to public; commit;
connect '&DB' user 'ana' password 'a1';
select * from t; select * from vt; select * from p; select current_user, current_role from rdb$database; insert into t values(2,2,'y'); select next value for g from rdb$database;
create table z(a int); drop table t; alter table t add q int; grant select on t to beto;
set role leitor; select * from t; select current_role from rdb$database; delete from t; set role chefe; set role none; select current_role from rdb$database;
connect '&DB' user 'ana' password 'a1' role 'LEITOR';
select id, v from t; select current_role from rdb$database; update t set v=1;
connect '&DB' user 'beto' password 'b1';
insert into t(id) values(3); update t set v=5; update t set v=5 where id=3; update t set id=5; select * from t; select v from t; commit;
connect '&DB' user 'beto' password 'errada';
connect '&DB' user 'sysdba' password 'masterkey';
select id, v from t order by id;
grant chefe to beto with admin option; grant leitor to role chefe; grant default chefe to beto; grant create table to user beto; grant all on u to beto with grant option; commit;
connect '&DB' user 'beto' password 'b1';
select current_role from rdb$database; create table dele(a int); commit; insert into dele values(1); select * from dele; select * from t;
grant select on u to ana; grant chefe to ana; grant select on t to ana; commit; set role chefe; select id from t order by id;
connect '&DB' user 'sysdba' password 'masterkey';
revoke select on u from beto; revoke all on all from ana; revoke grant option for insert on u from beto; commit;
select rdb$user, rdb$grantor, rdb$privilege, rdb$grant_option, rdb$relation_name, rdb$field_name, rdb$user_type, rdb$object_type from rdb$user_privileges where rdb$relation_name in ('T','U','LEITOR','CHEFE','P','VT','DELE') and rdb$user<>'SYSDBA' order by 5,1,3,6;
revoke select on t from role leitor; revoke select on t from role leitor; commit;
alter user beto active; alter user beto inactive; commit;
connect '&DB' user 'beto' password 'b1';
connect '&DB' user 'sysdba' password 'masterkey';
select sec$user_name, sec$first_name, sec$active, sec$admin from sec$users where sec$user_name in ('ANA','BETO') order by 1;
alter user beto active password 'novo'; commit;
connect '&DB' user 'beto' password 'novo';
select current_user from rdb$database; alter user beto set lastname 'Silva'; alter user ana password 'x'; drop user ana; create user caio password 'c'; commit;
set term ^;
create function f1() returns int as begin return 1; end^
set term ;^
connect '&DB' user 'sysdba' password 'masterkey';
set term ^;
create procedure sec1 sql security definer returns(n int) as begin select count(*) from t into n; suspend; end^
set term ;^
set term ^;
create procedure sec2 sql security invoker returns(n int) as begin select count(*) from t into n; suspend; end^
set term ;^
grant execute on procedure sec1 to public; grant execute on procedure sec2 to public; revoke insert,update on t from beto; commit;
connect '&DB' user 'beto' password 'novo';
select * from sec1; select * from sec2;
connect '&DB' user 'sysdba' password 'masterkey';
drop role leitor; drop user ana; drop user beto; commit; select count(*) from rdb$user_privileges where rdb$relation_name='LEITOR'; drop user ninguem;
