//! RSQL: servidor SQL compatível com o Firebird 5.

pub mod agg;
pub mod ast;
pub mod catalog;
pub mod charset;
pub mod compile;
pub mod datetime;
pub mod ddl;
pub mod decimal;
pub mod dml;
pub mod error;
pub mod events;
pub mod exec;
pub mod funcs;
pub mod lexer;
pub mod optimizer;
pub mod parser;
pub mod parser_ddl;
pub mod pattern;
pub mod plan;
pub mod psql;
pub mod sec;
pub mod srp;
pub mod stmt;
pub mod store;
pub mod sys;
pub mod value;
