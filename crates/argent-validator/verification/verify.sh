#!/usr/bin/env bash
# Replay the translation proofs with the tools installed by setup.sh.
set -euo pipefail
crate=$(cd "$(dirname "$0")/.." && pwd -P)
home=${AENEAS_HOME:-${XDG_CACHE_HOME:-$HOME/.cache}/argent/aeneas-6aaefc2}
if [[ ! -x $home/bin/charon || ! -x $home/bin/aeneas || ! -s $home/leanpath ]]; then
    echo 'Run crates/argent-validator/verification/setup.sh or set AENEAS_HOME to an existing installation.' >&2
    exit 1
fi
home=$(cd "$home" && pwd -P)
export PATH="$home/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
export RUSTUP_HOME="$home/rustup" RUSTUP_TOOLCHAIN=nightly-2026-11-25
lean="$home/lean-4.36.0-linux/bin/lean"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:$(<"$home/leanpath")"

charon rustc --preset=aeneas --sysroot=default --error-on-warnings \
    --start-from crate::rule5::validate --start-from crate::expression::equivalent --start-from crate::outputs::enforces --start-from crate::outputs::ordered \
    --start-from crate::check::frames::verify \
    --start-from crate::check::coverage::check \
    --start-from crate::check::roles::check \
    --start-from crate::check::matching::unique \
    --start-from crate::check::matching::count \
    --start-from crate::check::check_entry \
    --start-from crate::check::actor \
    --start-from crate::check::program \
    --start-from crate::check::routes::check \
    --start-from crate::check::fixed::needs_fixed_script \
    --start-from crate::check::fixed::valid_constant \
    --start-from crate::check::fixed::valid_binding \
    --start-from crate::check::successor::check \
    --start-from crate::check::delegate::check \
    --start-from crate::check::peers::check \
    --start-from crate::check::outputs::check \
    --start-from crate::check::expression::check \
    --start-from crate::check::groups::check \
    --start-from crate::check::bus::check \
    --start-from crate::ast::binding \
    --start-from crate::check::fixed::check \
    --start-from crate::check::outputs::exact \
    --start-from crate::check::frames::checked_span_end \
    --start-from crate::check::rule5::check \
    --start-from crate::mixed::ordered --start-from crate::frames::first_conflict \
    --start-from crate::delegate::validate \
    --start-from crate::groups::enforces --start-from crate::groups::batchable \
    --start-from crate::peers::ordered --start-from crate::peers::ranged --start-from crate::peers::traverses \
    --start-from crate::routes::selector_fits --start-from crate::routes::slot_access \
    --start-from crate::bus::frame --start-from crate::bus::selector \
    --dest-file "$out/validator.llbc" -- \
    "$crate/src/lib.rs" --crate-name validator --crate-type lib --edition 2024 \
    --target x86_64-unknown-linux-gnu -C overflow-checks=yes --out-dir "$out"
aeneas -backend lean -namespace Validator -dest "$out" -no-progress-bar \
    -loops-to-rec -all-computable -warnings-as-errors "$out/validator.llbc"
"$lean" -DwarningAsError=true -o Validator.olean Validator.lean
check_module() {
    local module=$1
    "$lean" -DwarningAsError=true --root="$crate/verification" \
        -o "$module.olean" "$crate/verification/$module.lean"
}

# Keep review definitions independent from proof files. Always start in
# a fresh directory so old .olean files cannot provide missing definitions.
check_module Semantics
check_module ReaderSpec
check_module Review
for module in Gate Binding Matching Coverage Frames FrameSpan ReaderFrames Routes Groups ReaderGroups Delegate Outputs Exact Mixed Peers Rule5 ReaderRule5 Transition Delegation Expressions Bus Roles Fixed ReaderOutputs ReaderBus ReaderExpression; do
    check_module "$module"
done
"$lean" -DwarningAsError=true "$crate/verification/Soundness.lean"
