create domain dt as varchar(9) default 'abc';
create domain dn as int default 7 not null;
create table tt(a dt, b dn);
set term ^;
create procedure p1(b dt) returns(s dt, s2 type of dt, s3 type of column tt.a, n dn) as declare v dt; declare v2 dt default 'q'; declare v3 type of dt; begin suspend; s=v||'-'; s2=v3; s3=v2; suspend; end^
create function f1 returns dt as declare v dn; begin return v; end^
execute block returns(s dt, v dn) as declare x dt; begin suspend; s=x; suspend; end^
create package pk as begin procedure p returns (s dt); end^
create package body pk as begin procedure p returns (s dt) as begin suspend; end end^
set term ;^
commit;
select * from p1('x'); select f1() from rdb$database; select * from pk.p;
create table c(a int not null, b int, constraint ck check(b>0));
insert into c values(null,-1);
create domain dc as int check(value>0);
create table c3(a dc, b int, constraint ck3 check(b>0), c int not null);
insert into c3 values(-1,-1,null);
insert into c3 values(-1,1,null);
insert into c3 values(1,1,null);
update c3 set a=1;
insert into c3 values(1,1,1); 
update c3 set c=null, b=-1;
set term ^;
create trigger c3a for c3 before insert as begin new.b=5; new.c=1; end^
create trigger c3b for c3 before insert position 32767 as begin new.b=-5; new.c=1; end^
set term ;^
insert into c3 values(1,-1,null);
commit; drop table c; drop table c3; drop package pk; drop procedure p1; drop function f1; drop table tt; drop domain dt; drop domain dn; drop domain dc;
create table q1(a char(4) character set octets, b varchar(4) character set octets, c binary(4), d varbinary(4), e blob segment size 100, f blob, g blob sub_type text segment size 200);
create domain dn as int not null;
create domain dc as int default 3 not null check(value>0);
set term ^;
create procedure p2(a type of dn, b type of column q1.a, c dn, e int not null, f type of dc) returns (z type of dn) as declare v type of dc; begin z=a; suspend; z=v; suspend; end^
create function f2(a type of column q1.a, b type of dn) returns type of dn as begin return null; end^
create function f3() returns type of column q1.b as begin return null; end^
set term ;^
commit;
select rdb$parameter_name, rdb$null_flag, rdb$parameter_mechanism,rdb$relation_name, rdb$field_name from rdb$procedure_parameters where rdb$package_name is null order by rdb$parameter_type,rdb$parameter_number;
select rdb$function_name,rdb$argument_position, rdb$argument_name, rdb$null_flag, rdb$argument_mechanism,rdb$relation_name, rdb$field_name from rdb$function_arguments where rdb$package_name is null order by 1,2;
select * from p2(null,'a',1,1,-1);
select f2(null,null) from rdb$database;
select cast(null as type of dn), cast(-1 as type of dc) from rdb$database;
drop domain dn; drop domain dc;
show procedure p2;
commit;
create exception e1 'açé';
commit;
set list on;
select rdb$message, octet_length(rdb$message), char_length(rdb$message) from rdb$exceptions;
create table b(a int); 
create view vb as select a from b where a>1 with check option;
create view vc as select a from b where a>1 with check option ;
create view vd as with x as (select a from b where a>1) select a from x;
commit;
set blob all;
select rdb$view_source from rdb$relations where rdb$relation_name starting 'V' order by rdb$relation_name;
set term ^;
create trigger tvb for vb before insert as begin insert into b values(new.a); end^
create trigger tvb2 for vb before update as begin update b set a=new.a; end^
set term ;^
insert into vb values(0);
insert into vb values(3);
update vb set a=0;
select * from b;
select hash(lpad('',60,'éàçabc')), hash(x'FF80FF'), hash(lpad('',300,'texto ')), hash('áéíóúâêôãõ'), hash(lpad('', 33, x'F1')) from rdb$database;
