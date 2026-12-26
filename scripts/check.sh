#!/usr/bin/env bash
# Build one problem folder and check the axioms of its main theorem:
#   scripts/check.sh 21.128
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
problem=${1:?usage: scripts/check.sh PROBLEM, for example 21.128}
read -r theorem module < <(python3 -I - "$problem" <<'PY'
import json, sys
row = next(r for r in json.load(open("problems/index.json")) if r["problem"] == sys.argv[1])
print(row["theorem"], row["module"])
PY
)
cd "problems/$problem"
lake exe cache get
lake build
check=$(mktemp --suffix=.lean)
trap 'rm -f "$check"' EXIT
printf 'import %s\n#print axioms %s\n' "$module" "$theorem" > "$check"
output=$(lake env lean "$check")
printf '%s\n' "$output"
python3 -I - "$output" <<'PY'
import re, sys
text = sys.argv[1]
if "does not depend on any axioms" not in text:
    names = re.search(r"depends on axioms: \[([^\]]*)\]", text)
    if not names:
        sys.exit("AXIOMS=FAIL no axiom report")
    extra = {n.strip() for n in names[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        sys.exit(f"AXIOMS=FAIL {sorted(extra)}")
print("AXIOMS=PASS")
PY
