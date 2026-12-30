create table r (id int, nome varchar(20)); commit;
connect '&DB' user 'sysdba' password 'masterkey';
create database '&EXT' user 'sysdba' password 'masterkey' default character set utf8;
create table r (id int, nome varchar(20));
create exception ex1 'falhou @1';
create exception ex2 'sem parametro';
create role papel;
grant select on r to papel;
insert into r values (1,'um'); insert into r values (3,'três');
set term ^;
create procedure er(a int) as begin if (a=1) then exception ex1 using ('aqui'); if (a=2) then exception ex1; if (a=3) then exception ex2 'texto dado'; if (a=4) then exception ex2; end^
create procedure ch returns (a char(5), b varchar(5), c char(3) character set octets, d varchar(5) character set win1252, e char(5) character set none) as begin a='três'; b='é'; c=x'0102'; d='ção'; e='ab'; suspend; end^
commit^
connect '&DB' user 'sysdba' password 'masterkey'^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=?+?') (3,0) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=? or id=?+?') (3,2,0) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=:p or id=:p+:k') (p:=3,k:=0) on external '&EXT' as user 'sysdba' password 'masterkey' into y; suspend; end^
execute block returns(y varchar(20)) as begin execute statement ('select nome from r where id=:p or id=:p+:k') (p:=3,k:=0) into y; suspend; end^
execute block as begin execute statement ('execute procedure er(1)') on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block as begin execute statement ('execute procedure er(2)') on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block as begin execute statement ('execute procedure er(3)') on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block as begin execute statement ('execute procedure er(4)') on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block returns(a varchar(9)) as begin for execute statement ('select 1 from r where nome=?')('três') on external '&EXT' as user 'sysdba' password 'masterkey' into a do suspend; end^
execute block returns(a varchar(31), b varchar(31), c varchar(31)) as begin execute statement 'select current_user, current_role, rdb$get_context(''SYSTEM'',''NETWORK_PROTOCOL'') from rdb$database' on external '&EXT' as user 'sysdba' password 'masterkey' role 'PAPEL' into a,b,c; suspend; end^
execute block returns(a varchar(31)) as begin execute statement ('select id from r where id=:x and id=:falta')(x:=1) on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; end^
execute block returns(a varchar(31)) as begin execute statement ('select id from r where id=:x and id=:falta')(x:=1, y:=2) on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; end^
execute block returns(a varchar(31)) as begin execute statement ('select id from r where id=:x /* :nada')(x:=1) on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; end^
execute block returns(a varchar(31)) as begin execute statement ('execute block (a int = :x) returns (y int) as begin y = :a; suspend; end')(x:=7) on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; end^
execute block as begin execute statement ('update r set nome=? where id=?')('longo demais para vinte caracteres', 1) on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block as begin execute statement ('update r set nome=? where id=?')('x', 'abc') on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block returns(a int, b varchar(20)) as begin execute statement ('update r set nome=? where id=? returning id, nome')(null, 1) on external '&EXT' as user 'sysdba' password 'masterkey' into a,b; suspend; end^
execute block returns(a int, b varchar(20)) as begin for execute statement ('update r set nome=''z'' returning id, nome') on external '&EXT' as user 'sysdba' password 'masterkey' into a,b do suspend; end^
execute block as begin execute statement ('update r set nome=''z'' returning id, nome') on external '&EXT' as user 'sysdba' password 'masterkey'; end^
execute block returns (a int) as begin execute statement ('update r set nome=''z'' where id=99 returning id') on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; end^
execute block returns (a int) as begin execute statement ('execute procedure er(0)') on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; end^
execute block returns (a int) as begin for execute statement ('delete from r where id=99') on external '&EXT' as user 'sysdba' password 'masterkey' into a do suspend; end^
execute block returns (a varchar(50)) as begin execute statement ('select 1/0 from rdb$database') on external '&EXT' as user 'sysdba' password 'masterkey' into a; suspend; when any do begin a = gdscode||' '||sqlstate||' '||sqlcode; suspend; end end^
rollback^
commit^
connect '&EXT' user 'sysdba' password 'masterkey'^
drop database^
connect '&DB' user 'sysdba' password 'masterkey'^
set term ;^
