#!/bin/sh
# Build the two proof trees in a new directory. Run from the repository root.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/collatz-proof.XXXXXXXX")
out=$(cd "$out" && pwd)
echo "Build directory is $out"
git clone --no-checkout https://github.com/bbobcik/math.git "$out/math"
git -C "$out/math" checkout --detach db25ce5e602e91eae0480e6595f6dee304c51d9a
cd "$out/math/collatz/marked"
lake env true
test "$(git -C .lake/packages/CPrimeOriginal rev-parse HEAD)" = abebb367e66a9bc160b644778bf053689e194212
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
awk '/^(public )?import Mathlib\./ {print $NF}' \
  .lake/packages/CPrimeOriginal/cprime/*.lean \
  .lake/packages/CPrimeOriginal/cprime/Ternary/*.lean \
  ./*.lean Marked/*.lean Profile/*.lean "$here"/shortcut/*.lean "$here"/ordinary/*.lean \
  | LC_ALL=C sort -u > "$out/imports.txt"
xargs lake exe cache get < "$out/imports.txt"
LEAN_NUM_THREADS=4 lake build Profile.Limit
for kind in shortcut ordinary; do
  lake env python3 -B "$here/verify.py" "$kind" --build "$out/$kind" "$@"
done
echo "Completed both proof trees in $out"
