#!/bin/sh
# Checks the Lean development of this folder. Needs `lake` of Lean 4.35.0-rc2 in the PATH, git and network access
# to GitHub for the first run. Only the needed part of Mathlib (about 1,050 modules) is built, from source.
# Exits with a non-zero status if anything fails.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$here/logs"
cd "$here/lean"
command -v lake >/dev/null || { echo "lake not found"; exit 2; }
if grep -nE '(^|[^A-Za-z_#])(sorry|admit|axiom|native_decide|unsafe|implemented_by)([^A-Za-z_]|$)' T1172.lean T1172/*.lean T1172/BHT/*.lean; then
  echo "FAIL: forbidden word in the sources"; exit 1
fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake build T1172 > "$here/logs/build.log" 2>&1 || { tail -40 "$here/logs/build.log"; echo "FAIL: build"; exit 1; }
grep "depends on axioms" "$here/logs/build.log" | sed 's/^info: //' | LC_ALL=C sort > "$here/logs/axioms.log"
n=$(wc -l < "$here/logs/axioms.log")
bad=$(grep -vc "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$here/logs/axioms.log" || true)
[ "$n" -eq 20 ] || { echo "FAIL: expected 20 axiom reports, found $n"; exit 1; }
[ "$bad" -eq 0 ] || { echo "FAIL: unexpected axioms"; exit 1; }
: > "$here/logs/checker.log"
for m in Basic Main Parts Words Neg Statement BHT.Thin BHT.Node BHT.Step BHT.Final FormalConjectures; do
  lake env leanchecker "T1172.$m" >> "$here/logs/checker.log" 2>&1 || { echo "FAIL: leanchecker $m"; exit 1; }
  echo "leanchecker T1172.$m: ok" >> "$here/logs/checker.log"
done
if command -v nanoda_bin >/dev/null && command -v leanexport >/dev/null; then
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  lake env leanexport T1172 -- T1172.erdos_1172 T1172.part2_strong T1172.theoremC T1172.not_arrow_square \
    T1172.extension T1172.theoremA T1172.theoremB T1172.bht T1172.part3_gch T1172.FC.part1 T1172.FC.part2 \
    T1172.FC.part3 T1172.FC.part3_of_BHT T1172.FC.part5 > "$tmp/export.ndjson"
  printf '{"export_file_path":"%s","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":2,"pp_declars":["T1172.erdos_1172","T1172.Arrow","T1172.GCH","T1172.bht","T1172.part3_gch"],"pp_to_stdout":true,"print_success_message":true}\n' "$tmp/export.ndjson" > "$tmp/c.json"
  nanoda_bin "$tmp/c.json" > "$here/logs/nanoda.log" 2>&1 || { tail -5 "$here/logs/nanoda.log"; echo "FAIL: nanoda"; exit 1; }
  tail -1 "$here/logs/nanoda.log"
else
  echo "nanoda not available: second kernel skipped"
fi
echo "ALL CHECKS PASSED"
