#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra -pedantic walk.cpp -o "$d/walk"
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check.cpp -o "$d/check"
"$d/walk" 16384 100000 16384 > "$d/traces"
if [ "$#" = 1 ]; then
    cp "$1" "$d/table"
else
    curl -fSsL https://oeis.org/A361629/b361629.txt -o "$d/table"
fi
echo "170c307800eb541dc0cfcb32f3f9d123126fa0b28b498522ea24eecc73791b77  $d/table" | sha256sum --check
python3 reference.py "$d/table" "$d/traces" | diff -u reference.log -
"$d/check" | diff -u direct.log -
"$d/walk" 20000000 2500000 0 | diff -u trial.log -
"$d/walk" 100000000 10000000 0 | diff -u run.log -
echo 'Both tie rules and the independent 20-million-term replay agree with the saved logs.'
