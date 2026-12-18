#!/bin/sh
# Run in this directory with Lean 4.29 and the Mathlib oleans on LEAN_PATH.
set -eu
lean --version
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Visit Window Explore Assembly IIC Common Tail Trim; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  echo "$f checked"
done
lean -DwarningAsError=true Audit.lean > replay-axioms.txt
cmp axioms.txt replay-axioms.txt
echo '58 theorem reports match'
