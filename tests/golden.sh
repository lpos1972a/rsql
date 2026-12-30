#!/bin/bash
# Compara o RSQL com as saídas de um Firebird 5.0.4 real, guardadas em tests/golden.
# Requer um rsqld em execução e o isql do Firebird no PATH (ou em $ISQL).
# O teste extfile requer --external-dir (ExternalFileAccess no Firebird) e deixa arquivos golden_* no diretório.
# Com GRAVAR=1, as saídas passam a ser a nova referência.
# Uso: ISC_PASSWORD=senha tests/golden.sh [127.0.0.1/3050] [teste...]
cd "$(dirname "$0")" || exit 1
host=${1:-127.0.0.1/3050}; shift
: "${ISC_PASSWORD:?defina ISC_PASSWORD com a senha do SYSDBA}"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
rc=0
for f in ${@:-expr query join dml psql feat priv array ext extprm exttx extfile crypt map only5 dom}; do
  db="$host:${BASE:-}golden_$f.fdb"; ext="$host:${BASE:-}golden_${f}_x.fdb"
  { echo "create database '$db' user 'sysdba' password '$ISC_PASSWORD' default character set utf8;"
    sed "s|&DB|$db|g; s|&EXT|$ext|g; s|&F|golden_$$_|g; s|password 'masterkey'|password '$ISC_PASSWORD'|g" "sql/$f.sql"; echo "commit; connect '$db' user 'sysdba' password '$ISC_PASSWORD'; drop database;"; } > "$tmp/$f.sql"
  "${ISQL:-isql}" -q -user sysdba -i "$tmp/$f.sql" 2>&1 |
    sed -E "s|$tmp|/tmp|; s|$host:${BASE:-}golden|HOST:golden|g; s|golden_$$_|golden_|g; s/^( *)[0-9a-f]+:[0-9a-f]+ \$/\1ID /; s/ +[0-9a-f]+:[0-9a-f]+ ?/ BLOB /g" > "$tmp/$f.out"
  [ -n "$GRAVAR" ] && cp "$tmp/$f.out" "golden/$f.out"
  n=$(diff <(sed -E 's/ *$//; s/^ *ID$/ID/' "golden/$f.out") <(sed -E 's/ *$//; s/^ *ID$/ID/' "$tmp/$f.out") | tee "$tmp/$f.diff" | grep -c '^[<>]')
  echo "$f: $n linhas diferentes de $(wc -l < "golden/$f.out")"
  [ "$n" = 0 ] || { rc=1; [ -n "$V" ] && cat "$tmp/$f.diff"; }
done
exit $rc
