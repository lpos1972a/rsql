#!/bin/bash
# Leva os bancos de tests/fbk ao Firebird: restaura no RSQL, grava de novo como .fbk, restaura no destino
# e compara conteúdo e comportamento com tests/golden/fbk_*.out. Cada banco vai duas vezes: com tudo na
# cópia, e com -ol, que põe no script que a acompanha o que precisa de compilação.
# Os números dos gatilhos CHECK_n não contam, porque o destino os escolhe de novo.
# Requer o gbak e o isql do Firebird no PATH (ou em $GBAK e $ISQL) e um diretório que os dois servidores vejam.
# Sem destino, o próprio RSQL restaura a cópia.
# Uso: ISC_PASSWORD=senha tests/fbkout.sh [RSQL] [destino] [diretório]
cd "$(dirname "$0")" || exit 1
rsql=${1:-127.0.0.1/3050}; to=${2:-$rsql}; dir=${3:-/tmp}; seen=${SEEN:-$dir}
: "${ISC_PASSWORD:?defina ISC_PASSWORD com a senha do SYSDBA}"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
gbak="${GBAK:-gbak}"; isql="${ISQL:-isql}"; rc=0
norm() { sed -E "s/CHECK_[0-9]+/CHECK_n/" "$1"; }
for f in b2 b4 b5; do
  a="$dir/fbkout_$f.fdb"; b="$dir/fbkout_${f}_x.fbk"; c="$seen/fbkout_${f}_y.fdb"
  "$gbak" -rep -user sysdba -se "$rsql:service_mgr" "${FBK:-$PWD/fbk}/$f.fbk" "$a" 2>&1 | grep ERROR
  for op in "" -ol; do
    rm -f "$b" "$b.sql"; : > "$tmp/$f.err"
    "$gbak" -b -t $op -user sysdba -se "$rsql:service_mgr" "$a" "$b" 2>&1 | grep ERROR
    chmod a+r "$b"
    "$gbak" -rep -user sysdba -se "$to:service_mgr" "$seen/fbkout_${f}_x.fbk" "$c" 2>&1 | grep ERROR
    if [ -n "$op" ]; then
      cp "$b.sql" "$tmp/$f.x.sql"
      "$isql" -q -ch utf8 -user sysdba "$to:$c" -i "$tmp/$f.x.sql" 2>&1 | tee "$tmp/$f.err"
    elif [ -e "$b.sql" ]; then
      echo "a cópia não ficou completa"; tee "$tmp/$f.err" < "$b.sql"
    fi
    { cat "fbk/$f.test"; echo "commit; drop database;"; } > "$tmp/$f.sql"
    "$isql" -q -ch utf8 -user sysdba "$to:$c" -i "$tmp/$f.sql" 2>&1 |
      sed -E 's/ +[0-9a-f]+:[0-9a-f]+ ?$/ BLOB/; s/ *$//; s/^-(At [a-z]+ )/\1/; /^After line /d' > "$tmp/$f.out"
    n=$(diff <(norm "golden/fbk_$f.out") <(norm "$tmp/$f.out") | tee "$tmp/$f.diff" | grep -c '^[<>]')
    echo "$f $op: $n linhas diferentes de $(wc -l < "golden/fbk_$f.out"), $(grep -c . "$tmp/$f.err") linhas de erro"
    [ "$n" = 0 ] && [ ! -s "$tmp/$f.err" ] || { rc=1; [ -n "$V" ] && cat "$tmp/$f.diff"; }
  done
  echo "drop database;" > "$tmp/fim.sql"; "$isql" -q -user sysdba "$rsql:$a" -i "$tmp/fim.sql" 2>&1; rm -f "$b" "$b.sql"
done
exit $rc
