# Origem de dados

O código do RSQL foi escrito do zero em Rust e não contém código do Firebird.

Os arquivos em `data/` (mensagens e códigos de erro, nomes de tabelas e campos de sistema, charsets,
collations, palavras reservadas e fusos horários) reproduzem dados do Firebird 5, necessários para que
os clientes existentes funcionem. As saídas em `tests/golden/` foram geradas por um Firebird 5.0.4.
O Firebird é distribuído sob as licenças IDPL e IPL, reproduzidas em `licenses/`.

Firebird é marca da Firebird Foundation. O RSQL é um projeto independente, sem ligação com ela.
