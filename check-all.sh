#!/bin/sh
# Prove everything again, then run every checker and test this machine can, side by side.
cd "$(dirname "$0")" || exit 1
python3 build.py || exit 1
out=$(mktemp -d)
try() { n=$1; shift; ( "$@" > "$out/$n" 2>&1 && echo "pass  $n" || { echo "FAIL  $n"; tail -5 "$out/$n"; touch "$out/failed"; } ) & }
try check.py python3 check.py
try bad-proofs.py python3 tools/bad-proofs.py
if command -v node > /dev/null; then
  try check.js node check.js
  try bad-proofs.js node tools/bad-proofs.js
  if command -v google-chrome-stable > /dev/null; then try page node tools/page-test.js; else echo "skip  page (no Chrome here)"; fi
else echo "skip  check.js and the page (no node here)"; fi
wait
if [ -e "$out/failed" ]; then rm -r "$out"; echo "something is wrong"; exit 1; fi
rm -r "$out"
echo "all good"
