create database 'b4.fdb' default character set utf8;
create exception elong 'ééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééééx';
create role rr; comment on role rr is 'x';
create domain dnn as int; create domain dt3 as varchar(10) default 'a''b' not null;
create collation ck for win1252 from win_ptbr; comment on collation ck is 'cocom'; comment on character set utf8 is 'cs com';
create table a1 (id int not null primary key, a integer[1:4], b varchar(6)[2,3], d numeric(9,2)[3], f timestamp[2], g char(3)[-1:1], h double precision[2], i int128[2], j boolean[3], l decfloat(16)[2], m date[2], n varchar(4)[2] character set utf8, s smallint[3], bi bigint[2], tz time with time zone[2], fl float[3], ob char(3)[2] character set octets);
set term ^;
create function xsum (n1 int, n2 int) returns int external name 'udrcpp_example!sum_args' engine udr^
create procedure xgen (s int not null, e int not null) returns (n int not null) external name 'udrcpp_example!gen_rows' engine udr^
create package pp as begin procedure a(x int); end^ create package body pp as begin procedure a(x int) as begin end end^
comment on package pp is 'pcom'^ comment on procedure pp.a is 'pacom'^ comment on procedure parameter pp.a.x is 'ppx'^
create view vv as select 1 as um, cast('x' as varchar(10)) dois from rdb$database^
comment on column vv.um is 'vcol'^
create procedure circ1 as begin end^ create procedure circ2 as begin execute procedure circ1; end^ alter procedure circ1 as begin execute procedure circ2; end^
create function fcalc(x int) returns int as begin return x+1; end^
create table usaf (x int, y computed by (fcalc(x)), check (fcalc(x) > 0))^
create trigger tdb active on transaction start position 5 as begin end^
create trigger tany before any ddl statement as begin end^
set term ;^
comment on trigger tdb is 'tdbc';
alter database include all to publication; alter database enable publication;
alter table a1 drop l; alter table a1 add l decfloat(16)[2]; alter table a1 add z int default 7 not null; alter table a1 alter z position 2;
create domain dcomp as int check (value > 0 and value < 10); comment on domain dcomp is 'dc'; create domain dcoll as varchar(5) collate win_ptbr;
create table tdcol (a dcomp not null, b dcoll, c dcomp constraint nnn not null, d int constraint ccc check (d in (1,2)));
alter domain dcomp set default 5; alter domain dcomp set not null;
