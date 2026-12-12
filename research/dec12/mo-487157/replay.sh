#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${OMA_FC:?Set OMA_FC to a project prepared by tools/check.sh on the R3 reduction}"
export ELAN_TOOLCHAIN=$(cat "$OMA_FC/lean-toolchain")
export LEAN_PATH="$PWD:$(cd "$OMA_FC"; lake env printenv LEAN_PATH)"
sha256sum SquareCorollaries.lean
lean -DautoImplicit=false -j3 -o SquareCorollaries.olean SquareCorollaries.lean
lean Audit.lean
