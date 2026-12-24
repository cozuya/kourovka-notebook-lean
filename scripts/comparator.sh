#!/usr/bin/env bash
# Judge one solution against its challenge with the pinned toolchain's `lake comparator`:
#   scripts/comparator.sh comparator/19_17.json
# Each theorem named in the configuration must have the same statement in both modules, depend
# only on the permitted axioms, and be accepted by Lean's kernel and by the toolchain's two bundled
# independent kernels, NanoDa and con-ron. Requires bubblewrap (`bwrap`) and a built project.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
config=${1:?usage: scripts/comparator.sh comparator/NAME.json}
for program in bwrap lake lean python3; do
  command -v "$program" >/dev/null || { printf 'Missing prerequisite: %s\n' "$program" >&2; exit 2; }
done
prefix=$(lean --print-prefix)
mkdir -p .build
python3 -I - "$config" "$prefix" <<'PY'
import json, sys
config = json.load(open(sys.argv[1]))
config["external_kernels"] = {"nanoda": [f"{sys.argv[2]}/bin/nanoda_bin"], "con-ron": [f"{sys.argv[2]}/bin/con-ron"]}
json.dump(config, open(".build/comparator.json", "w"), indent=2)
PY
lake comparator --config .build/comparator.json
printf 'COMPARATOR=PASS %s\n' "$config"
