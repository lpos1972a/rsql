set count on; set term ^;
create package pk as begin procedure soma(a int, b int default 2) returns(r int); function dobro(n int) returns int; procedure lista(n int) returns(i int); end^
create package body pk as begin
 function priv(n int) returns int as begin return n+1; end
 procedure soma(a int, b int) returns(r int) as begin r=a+b; end
 function dobro(n int) returns int as begin return priv(n)*2-2; end
 procedure lista(n int) returns(i int) as begin i=1; while (i<=n) do begin suspend; i=i+1; end end
end^
commit^
execute procedure pk.soma(1)^
execute procedure pk.soma(1,5)^
select pk.dobro(21) from rdb$database^
select * from pk.lista(3)^
select pk.priv(1) from rdb$database^
create table ev(id int generated always as identity (start with 10 increment by 5), t varchar(80), q timestamp default current_timestamp)^
create trigger d1 active after any ddl statement as begin in autonomous transaction do insert into ev(t) values(rdb$get_context('DDL_TRIGGER','EVENT_TYPE')||' '||rdb$get_context('DDL_TRIGGER','OBJECT_TYPE')||' '||rdb$get_context('DDL_TRIGGER','OBJECT_NAME')); end^
create trigger c1 on commit as begin rdb$set_context('USER_SESSION','N',coalesce(cast(rdb$get_context('USER_SESSION','N') as int),0)+1); end^
commit^
create table x1(a int, b computed by (a*2), c varchar(20) collate unicode_ci)^
create index ix1 on x1 computed by (upper(c))^
create unique index ix2 on x1(a) where c is not null^
alter table x1 add d date^
create or alter view vx as select a, b from x1^
drop view vx^
commit^
select id, t from ev order by id^
drop trigger d1^ drop trigger c1^ commit^
insert into ev(id,t) values(1,'x')^
insert into ev(id,t) overriding system value values(1,'x') returning id^
insert into x1(a,c) values(1,'Abc')^ insert into x1(a,c) values(1,null)^ insert into x1(a,c) values(1,null)^ insert into x1(a,c) values(1,'zz')^ insert into x1(a,c) values(2,'ABC')^
select a, b, c from x1 where c='abc' order by a^
select a, count(*) from x1 group by a order by a^
select c, count(*) from x1 group by c order by c^
execute block returns(a int, c varchar(20)) as
 declare k scroll cursor for (select a, c from x1 order by a, c);
begin
 open k; fetch last from k into a, c; suspend; fetch prior from k; a=k.a; c=k.c; suspend; fetch first from k into a, c; suspend; fetch absolute 2 from k into a, c; suspend; fetch relative 1 from k into a, c; suspend; fetch relative 10 from k into a, c; if (row_count=0) then begin a=-1; suspend; end close k;
end^
execute block returns(n int, s varchar(50)) as
 declare function f(x int) returns int as begin return x*x; end
 declare procedure p(x int) returns(y int) as begin y=x; suspend; y=x+1; suspend; end
begin
 n=f(5); s='func'; suspend;
 for select y from p(7) into n do begin s='proc'; suspend; end
end^
execute block returns(n int) as declare i int=0; begin
 l1: while (true) do begin i=i+1; if (i=2) then continue l1; if (i>4) then leave l1; n=i; suspend; end
end^
execute block returns(s varchar(100)) as begin
 begin exception ex; when any do begin s='a '||sqlstate||' '||gdscode||' '||sqlcode; suspend; end end
end^
create exception ex 'valor @1 de @2'^ commit^
execute block returns(s varchar(100)) as begin
 begin exception ex using(3,'x'); when exception ex do begin s=rdb$error(message); suspend; s=rdb$error(exception); suspend; end end
 begin n=1/0; when gdscode arith_except do begin s='div'; suspend; end end
end^
execute block returns(s varchar(100)) as declare n int; begin
 begin exception ex using(3,'x'); when exception ex do begin s=rdb$error(message); suspend; s=rdb$error(exception); suspend; end end
 begin n=1/0; when gdscode arith_except do begin s='div '||rdb$error(gdscode); suspend; end end
 begin n=cast('a' as int); when sqlstate '22018' do begin s='conv'; suspend; end end
 begin execute statement 'select foo from bar'; when sqlcode -204 do begin s='tab'; suspend; end end
 begin insert into ev(id,t) overriding system value values(1,'x'); insert into x1(a,c) values(2,'q'); when any do begin s=sqlstate; suspend; end end
end^
execute block returns(a int, n int) as declare v varchar(30)='x1'; begin
 for execute statement 'select a from '||v||' where a>=:m order by a' (m:=1) with caller privileges into a do begin n=row_count; suspend; end
 update x1 set d=current_date where a=1; n=row_count; a=-1; suspend;
 merge into x1 using (select 5 q from rdb$database) z on x1.a=z.q when not matched then insert(a,c) values(z.q,'m'); n=row_count; suspend;
 for select a from x1 order by a as cursor cc do begin if (cc.a=5) then delete from x1 where current of cc; end
 select count(*) from x1 into n; suspend;
end^
create procedure sr(n int) returns(k int, f bigint) as begin k=n; if (n<=1) then f=1; else begin execute procedure sr(n-1) returning_values :k, :f; f=f*n; k=n; end suspend; end^
commit^
select * from sr(6)^
select r.a, s.f from x1 r left join sr(r.a) s on 1=1 order by 1,2^
create trigger tb for x1 before insert or update or delete as begin if (deleting) then exception ex using('del',old.a); if (updating and new.a<>old.a) then new.c='mudou'; if (inserting) then new.d=date '2020-01-01'; end^
commit^
delete from x1^ update x1 set a=9 where a=2 returning old.a, new.a, c^ insert into x1(a) values(70) returning a, d, b^
rollback^
select rdb$get_context('SYSTEM','ISOLATION_LEVEL'), rdb$set_context('USER_TRANSACTION','k','v'), rdb$get_context('USER_TRANSACTION','k') from rdb$database^
set term ;^
create table w(g int, o int, v int);
insert into w values(1,1,10);insert into w values(1,2,20);insert into w values(1,2,30);insert into w values(1,4,null);insert into w values(2,1,5);insert into w values(2,3,15); commit;
select g,o,v, rank() over(partition by g order by o) r, dense_rank() over(partition by g order by o) d, percent_rank() over(partition by g order by o) p, cume_dist() over(partition by g order by o) c, ntile(2) over(partition by g order by o,v) n from w order by g,o,v;
select g,o,v, lag(v) over(partition by g order by o,v) l, lead(v,1,-1) over(partition by g order by o,v) e, first_value(v) over(partition by g order by o,v) f, last_value(v) over(partition by g order by o,v) z, nth_value(v,2) over(partition by g order by o,v) x from w order by g,o,v;
select g,o, sum(v) over(partition by g order by o range between 1 preceding and current row) a, sum(v) over(partition by g order by o,v rows between unbounded preceding and 1 following) b, count(*) over(order by g, o range between current row and unbounded following) c, avg(v) over w1 d from w window w1 as (partition by g) order by g,o,v;
select sum(v) over(order by o groups between 1 preceding and current row) from w;
select g, sum(v) filter(where o>1) s, list(v,'-') l, count(distinct o) c, var_pop(v) vp, stddev_samp(v) sd from w group by g order by g;
select regr_slope(v,o), regr_intercept(v,o), corr(v,o), covar_pop(v,o), regr_count(v,o), regr_r2(v,o) from w;
select bin_xor_agg(v), bin_or_agg(v), bin_and_agg(v) from w; 
select * from (values(1,'a'),(2,'b')) as t(n,s);
select o, sum(v) from w group by rollup(o);
select iif(grouping(o)=1,1,0) from w group by o;
select first 1 skip 1 * from w order by v desc; select * from w order by v desc nulls last offset 1 row fetch next 2 rows only; select * from w order by v rows 2 to 3;
select * from w where v = maxvalue(5,10); select minvalue(3,1,2), maxvalue('a','b') from rdb$database;
select unicode_char(233), ascii_char(65), ascii_val('A'), hash('abc'), crypt_hash('abc' using sha256), base64_encode('abc'), base64_decode('YWJj'), hex_encode('abc'), blob_append(null,'a','b') from rdb$database;
select timestamp '2024-03-10 10:00:00 America/New_York' at time zone 'America/Sao_Paulo', extract(timezone_hour from timestamp '2024-03-10 10:00 -03:00'), dateadd(1 month to date '2024-01-31'), datediff(day from date '2024-01-01' to date '2024-03-01'), extract(week from date '2024-12-30'), last_day(of month from date '2024-02-10') from rdb$database;
select cast('2024-02-29' as date)+1, cast(date '2024-01-01' as timestamp), time '10:20:30.1234', extract(millisecond from time '10:20:30.1234'), extract(yearday from date '2024-03-01'), extract(weekday from date '2024-03-01') from rdb$database;
select 1/3, 1.0/3, 1.00/3.000, 1e0/3, cast(1 as decfloat)/3, cast(10 as numeric(38,5))/3, 7*0.1, mod(-7,3), power(2,10), round(2.345,2), round(-2.5), trunc(2.999,1), ceil(1.2), floor(-1.2), sign(-3), abs(-2.5), sqrt(2) from rdb$database;
select position('b' in 'abcb'), position('b','abcb',3), overlay('abcdef' placing 'XX' from 2 for 3), reverse('abc'), left('abc',2), right('abc',2), replace('aXbX','X','--'), trim(both 'x' from 'xxaxx'), trim(leading from '  a '), lpad('a',3,'-'), char_length('ação'), octet_length('ação'), upper('ação'), initcap('joão da silva') from rdb$database;
