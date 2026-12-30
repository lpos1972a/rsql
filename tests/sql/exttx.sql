create table r (id int, nome varchar(20)); insert into r values (1,'principal'); 
create user ana password 'ana'; create user beto password 'beto'; grant select on r to ana; commit;
connect '&DB' user 'sysdba' password 'masterkey';
create database '&EXT' user 'sysdba' password 'masterkey' default character set utf8;
create table r (id int, nome varchar(20));
create table big (id int, t blob sub_type text, b blob);
create role papel; grant papel to ana; grant select on r to papel; 
insert into r values (1,'um'); insert into r values (3,'três');
set term ^;
create procedure gera(n int) returns (i int, s varchar(100)) as begin i=0; while (i<n) do begin i=i+1; s=rpad('',100,i); suspend; end end^
create procedure lento as declare n bigint=0; begin while (1=1) do n=n+1; end^
commit^
connect '&DB' user 'sysdba' password 'masterkey'^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?') (3) on external '&EXT' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?') (3) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?') (3) on external '&EXT' as user 'sysdba' password 'errada' into y; suspend; end^
execute block returns(y varchar(20), z varchar(20)) as begin execute statement ('select current_user, current_role from rdb$database') on external '&EXT' as user 'ana' password 'ana' role 'papel' into y, z; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?') (3) on external '&EXT' as user 'ana' password 'ana' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?') (3) on external '&EXT' as user 'ana' password 'ana' role 'papel' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?') (1) on external '/tmp/mainx.fdb' into y; suspend; end^
execute block returns(y varchar(20), z varchar(20)) as begin execute statement ('select current_user, nome from r') as user 'ana' password 'ana' into y, z; suspend; end^
execute block returns(y varchar(20), z varchar(20)) as begin execute statement ('select current_user, nome from r') as user 'beto' password 'beto' into y, z; suspend; end^
insert into r values (5,'local')^
execute block returns(y int) as begin execute statement ('select count(*) from r') as user 'ana' password 'ana' into y; suspend; execute statement ('select count(*) from r') into y; suspend; end^
commit^
execute block returns(y int, z int, w int) as begin for execute statement ('select count(*), sum(i), max(char_length(s)) from gera(5000)') on external '&EXT' as user 'sysdba' password 'masterkey' into y,z,w do suspend; end^
execute block returns(y int, z bigint, w int) as declare i int; declare s varchar(100); begin y=0; z=0; w=0; for execute statement ('select i, s from gera(5000)') on external '&EXT' as user 'sysdba' password 'masterkey' into i,s do begin y=y+1; z=z+i; w=w+char_length(s); end suspend; end^
execute block returns(y int) as declare i int; declare s varchar(100); begin y=0; for execute statement ('select i, s from gera(5000)') on external '&EXT' as user 'sysdba' password 'masterkey' into i,s do begin y=y+1; if (y=300) then leave; end suspend; end^
execute block returns(y int) as declare b blob sub_type text; begin b=rpad('',30000,'é'); b=b||b||b||b; execute statement ('insert into big values (?,?,?)')(1,:b,:b) on external '&EXT' as user 'sysdba' password 'masterkey'; execute statement ('select t from big') on external '&EXT' as user 'sysdba' password 'masterkey' into b; y=char_length(b); suspend; execute statement ('select b from big') on external '&EXT' as user 'sysdba' password 'masterkey' into b; y=octet_length(b); suspend; execute statement 'delete from big' on external '&EXT' as user 'sysdba' password 'masterkey' ; end^
commit^
execute block as begin execute statement 'insert into r values (10,''a'')' on external '&EXT' as user 'sysdba' password 'masterkey'; in autonomous transaction do execute statement 'insert into r values (11,''b'')' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
rollback^
execute block returns (y int) as begin for execute statement ('select id from r order by id') on external '&EXT' as user 'sysdba' password 'masterkey' into y do suspend; end^
execute block as begin in autonomous transaction do begin execute statement 'insert into r values (12,''b'')' on external '&EXT' as user 'sysdba' password 'masterkey';
  execute statement 'select 1/0 from rdb$database' ; end end^
commit^
execute block returns (y int) as begin for execute statement ('select id from r order by id') on external '&EXT' as user 'sysdba' password 'masterkey' into y do suspend; end^
execute block as begin execute statement 'insert into r values (13,''b'')' on external '&EXT' as user 'sysdba' password 'masterkey'; execute statement 'insert into r values (14,''b'')' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
commit retain^
execute block as begin execute statement 'insert into r values (15,''b'')' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
rollback retain^
execute block returns (y int) as begin for execute statement ('select id from r order by id') on external '&EXT' as user 'sysdba' password 'masterkey' into y do suspend; end^
savepoint a^
execute block as begin execute statement 'insert into r values (16,''b'')' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
rollback to a^
execute block returns (y int) as begin for execute statement ('select id from r order by id') on external '&EXT' as user 'sysdba' password 'masterkey' into y do suspend; end^
rollback^
set statement timeout 1000 millisecond^
execute block as begin execute statement 'execute procedure lento' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
set statement timeout 0^
create view ve as select 1 x from rdb$database^
create trigger tr for r before insert as begin execute statement ('insert into r values (?,?)')(new.id,new.nome) on external '&EXT' as user 'sysdba' password 'masterkey'; end^
commit^
insert into r values (20,'pelo trigger')^
commit^
execute block returns (y int, n varchar(20)) as begin for execute statement ('select * from r where id=20') on external '&EXT' as user 'sysdba' password 'masterkey' into y,n do suspend; end^
set transaction read only^
execute block as begin execute statement 'delete from r' on external '&EXT' as user 'sysdba' password 'masterkey'; end^
rollback^
connect '&EXT' user 'sysdba' password 'masterkey'^
select id, nome from r order by id, nome^
connect '&EXT' user 'sysdba' password 'masterkey'^
drop database^
connect '&DB' user 'sysdba' password 'masterkey'^
drop user ana^
drop user beto^
set term ;^
