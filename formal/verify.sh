#!/bin/sh
# From a source-only copy, compile every module and replay all declarations.
set -eu
cd "$(dirname "$0")"
if [ -n "${LEAN:-}" ]; then
    compiler=$LEAN
elif command -v lean >/dev/null 2>&1; then
    compiler=$(command -v lean)
else
    echo 'Install Lean 4.33.0 or set LEAN to the path of its compiler.' >&2
    exit 1
fi
bin=$(cd "$(dirname "$compiler")" && pwd)
PATH="$bin:$PATH"
export PATH
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
    *"version 4.33.0,"*) ;;
    *) echo 'Expected Lean 4.33.0.' >&2; exit 1 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
export LEAN_PATH="$work"
if grep -nE '(^|[^[:alnum:]_])(admit|sorry|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|run_elab|opaque)([^[:alnum:]_]|$)' ./*.lean; then
    echo 'Review unsupported declaration or proof escape.' >&2
    exit 1
fi
if grep -nE '(^|[[:space:]])partial[[:space:]]+(def|instance)' ./*.lean; then
    echo 'Review partial definitions.' >&2
    exit 1
fi
for m in Graph Tree TwoTree Arms Blockers Bridge Composition Root Face Local Auxiliary Partial Incidence FullBag SeparatorSwap Results \
    Extension GoodBag Orientation Depth FaceStep FaceAtlas RootAtlas Fork \
    Shadow Pivot OneNeighbor ZeroExit ZeroStart ZeroFinish Changes Trials FindHit Baseline \
    Multi OddCount Sole Reduction Main Greedy Exact Witness Solver Original; do
    printf 'Compiling %s.lean\n' "$m"
    lean -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
done
lean -DwarningAsError=true Audit.lean > "$work/audit"
cat "$work/audit"
expected=$(grep -c '^#print axioms ' Audit.lean)
awk -v expected="$expected" '
/depends on axioms: / {
    n++
    sub(/^.*depends on axioms: /, "")
    gsub(/propext|Classical[.]choice|Quot[.]sound|[ ,\[\]]/, "")
    if (length($0)) { print "Unexpected dependencies", $0; bad=1 }
}
/does not depend on any axioms/ { n++ }
END {
    if (bad || n != expected) exit 1
    print "Axiom audit passed for", n, "declarations."
}' "$work/audit"
leanchecker --fresh -v Original
lean -DwarningAsError=true --run Demo.lean > "$work/examples"
cmp examples.log "$work/examples"
tail -n 1 "$work/examples"
echo 'PASS: clean compilation, selected axiom audit and fresh kernel replay.'
