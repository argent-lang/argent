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
    --start-from crate::validate --start-from crate::expression::equivalent --start-from crate::outputs::enforces --start-from crate::outputs::ordered \
    --start-from crate::frames::first_conflict \
    --start-from crate::delegate::validate \
    --start-from crate::groups::enforces --start-from crate::groups::batchable \
    --start-from crate::peers::ordered --start-from crate::peers::ranged \
    --start-from crate::routes::selector_fits --start-from crate::routes::slot_access \
    --start-from crate::bus::frame --start-from crate::bus::selector \
    --dest-file "$out/validator.llbc" -- \
    "$crate/src/lib.rs" --crate-name validator --crate-type lib --edition 2024 \
    --target x86_64-unknown-linux-gnu -C overflow-checks=yes --out-dir "$out"
aeneas -backend lean -namespace Validator -dest "$out" -no-progress-bar \
    -loops-to-rec -all-computable -warnings-as-errors "$out/validator.llbc"
"$lean" -DwarningAsError=true -o Validator.olean Validator.lean
"$lean" -DwarningAsError=true --root="$crate/verification" -o Expressions.olean "$crate/verification/Expressions.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Bus.olean "$crate/verification/Bus.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Routes.olean "$crate/verification/Routes.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Groups.olean "$crate/verification/Groups.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Delegate.olean "$crate/verification/Delegate.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Frames.olean "$crate/verification/Frames.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Outputs.olean "$crate/verification/Outputs.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Peers.olean "$crate/verification/Peers.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Rule5.olean "$crate/verification/Rule5.lean"
"$lean" -DwarningAsError=true --root="$crate/verification" -o Delegation.olean "$crate/verification/Delegation.lean"
"$lean" -DwarningAsError=true "$crate/verification/Soundness.lean"
