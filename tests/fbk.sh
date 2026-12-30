#!/bin/bash
# Restaura os backups de tests/fbk, feitos pelo gbak do Firebird 5.0.4 (transportáveis, -nt e -zip), e compara
# o conteúdo e o comportamento dos bancos com os que o próprio Firebird restaura (tests/golden/fbk_*.out).
# Requer um rsqld em execução na mesma máquina e o gbak e o isql do Firebird no PATH (ou em $GBAK e $ISQL).
# Com GRAVAR=1, as saídas passam a ser a nova referência.
# Uso: ISC_PASSWORD=senha tests/fbk.sh [127.0.0.1/3050] [diretório dos bancos]
cd "$(dirname "$0")" || exit 1
host=${1:-127.0.0.1/3050}; dir=${2:-/tmp}
: "${ISC_PASSWORD:?defina ISC_PASSWORD com a senha do SYSDBA}"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
rc=0
for f in b2 b2-nt b2-zip b4 b4-nt b4-zip b5; do
  db="$dir/fbk_$f.fdb"; t=${f%%-*}
  "${GBAK:-gbak}" -rep -user sysdba -se "$host:service_mgr" "${FBK:-$PWD/fbk}/$f.fbk" "$db" 2>&1 | grep ERROR
  { cat "fbk/$t.test"; echo "commit; drop database;"; } > "$tmp/$f.sql"
  "${ISQL:-isql}" -q -ch utf8 -user sysdba "$host:$db" -i "$tmp/$f.sql" 2>&1 |
    sed -E 's/ +[0-9a-f]+:[0-9a-f]+ ?$/ BLOB/; s/ *$//; s/^-(At [a-z]+ )/\1/; /^After line /d' > "$tmp/$f.out"
  [ -n "$GRAVAR" ] && [ "$f" = "$t" ] && cp "$tmp/$f.out" "golden/fbk_$t.out"
  n=$(diff "golden/fbk_$t.out" "$tmp/$f.out" | tee "$tmp/$f.diff" | grep -c '^[<>]')
  echo "$f: $n linhas diferentes de $(wc -l < "golden/fbk_$t.out")"
  [ "$n" = 0 ] || { rc=1; [ -n "$V" ] && cat "$tmp/$f.diff"; }
done
exit $rc
