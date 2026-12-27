# Directed reachability in depth-three threshold circuits

The proof concerns exact computation on every assignment of the $n^2$ ordered adjacency bits. It counts incoming wire occurrences, including repetitions and skips. Thresholds accept score zero.

| Module | What to read |
|---|---|
| [Model](Model.lean) | The circuit, directed reachability, evaluation, depth and total wire count |
| [Layers](Layers.lean) and [Prune](Prune.lean) | The pruned circuit and the counts $B,M,F$ |
| [Statements](Statements.lean) | The rates, quantifiers and base-two logarithms |
| [BoolLift](BoolLift.lean) | `BoolLift.depth_three` for (1), `BoolLift.layer_bound` for (2), and their unfolded forms |
| [Concrete](Concrete.lean) | `BoolLift.depth_three_at` and `BoolLift.layer_at` for $n\ge 2^{32789}$ |
| [Sanity](Sanity.lean) | A three-vertex example with seven wires, including an extra occurrence of one signal |

## Build

Use Lean `leanprover/lean4:v4.37.1` (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with the dependencies in its `lake-manifest.json`. Start with Mathlib and those libraries built for this toolchain.

Run the following in Bash from the repository root, with the source files directly in `lean/`. Set `LEAN` to the absolute path of the matching `bin/lean` and `MATHLIB` to the absolute Mathlib checkout path. If the dependencies are siblings of Mathlib, set `PKGS` to their common parent. Otherwise the commands use Mathlib's own `.lake/packages`.

~~~bash
set -eu
: "${LEAN:?set LEAN to the absolute path of the Lean 4.37.1 executable}"
: "${MATHLIB:?set MATHLIB to the absolute path of the built Mathlib checkout}"
PKGS=${PKGS:-"$MATHLIB/.lake/packages"}
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
version=$("$LEAN" --version)
printf '%s\n' "$version"
grep -Fq 'version 4.37.1,' <<<"$version"
grep -Fq '6be762c4573d467cf3159beda61a8e74cc269a36' <<<"$version"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d "$PWD/lean/build.XXXXXXXX")
printf 'Build directory %s\n' "$out"
export TMPDIR="$out"
export LEAN_PATH="$out:$MATHLIB/.lake/build/lib/lean"
for dep in LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets
do
  lib="$PKGS/$dep/.lake/build/lib/lean"
  test -d "$lib"
  export LEAN_PATH="$LEAN_PATH:$lib"
done

modules='Model Sanity Layers Statements Prune Grid Tables Affine Decode Counting
WireCounts Compression Budget Law Charge Protocol Estimates Optimize Scale
Product RankSums Coarse Condition Coins Window Perturb MarkTail Orientation
Draws Discard Placement Ranking Prefix VariationPrice ShiftCurve Mesh Decoys
Greedy PivotProfile Admission Cover Pivot Variation Blocks Selectors
BlockPrice BlockLaw Near Marked MarkPrice Fibers Match Chain Entropy
Information Walsh WalshBound Shape PairPrice Paired Bins Groups Books Address
Subgauss Slots Parity Program Run Network Cut Traverse Frame Realize Board
Lost Project PivotCap Swing Incidence Coefficients Hybrid Stability Decompose
Events Rate Reduction Assemble Integrated Design Sampling SelectorStats
BoolLift Concrete'
for m in $modules
do
  "$LEAN" -j1 -M 5750 -R lean -o "$out/$m.olean" "lean/$m.lean" >"$out/$m.log" 2>&1 ||
    { cat "$out/$m.log" >&2; exit 1; }
  test -s "$out/$m.olean"
  awk '$1 == "#print" && $2 == "axioms" {
    printf "\047%s\047 depends on axioms: [propext, Classical.choice, Quot.sound]\n", $3
  }' "lean/$m.lean" >"$out/$m.expected"
  test -s "$out/$m.expected"
  diff -u "$out/$m.expected" "$out/$m.log"
done
cat "$out/BoolLift.log" "$out/Concrete.log"
~~~

This compiles the 93 modules needed for the two bounds and their explicit constants, plus the example. Each run writes objects and logs to a new directory. The script checks each module's output against its requested axiom reports. It expects exactly `[propext, Classical.choice, Quot.sound]` for each printed declaration. The layer bound applies to all stable pruned circuits. The proof uses a finite construction and does not check each intermediate argument of the report.

## Negative check

In the same shell run the two false claims below. Expect exit status 1 and two errors, one for `False` and one for `7 = 6`. The first claim rejects an accepting tie. The second omits a parallel occurrence.

~~~bash
if "$LEAN" -j1 -M 5750 -R lean --stdin >"$out/negative.log" 2>&1 <<'LEAN_EOF'
import Sanity
open BoolLift
example : accept 0 = false := by simp
example : Example.three.W = 6 := by rw [Example.three_W]; decide
LEAN_EOF
then
  echo "Unexpected acceptance" >&2
  exit 1
else
  status_code=$?
fi
cat "$out/negative.log"
test "$status_code" -eq 1
test "$(grep -c 'error:' "$out/negative.log")" -eq 2
grep -Fq '⊢ False' "$out/negative.log"
grep -Fq '7 = 6' "$out/negative.log"
grep -Fq 'is false' "$out/negative.log"
~~~
