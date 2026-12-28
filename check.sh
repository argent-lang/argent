#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

regen_examples=false
verify_translation=false

case "${1:-}" in
    "")
        ;;
    --regen-examples|--full|--verify)
        regen_examples=true
        if [ "$1" = "--verify" ]; then
            verify_translation=true
        fi
        ;;
    -h|--help)
        cat <<'USAGE'
Usage: ./check.sh [--regen-examples|--full|--verify]

Runs the standard local verification loop.

Options:
  --regen-examples, --full  Regenerate tracked example build outputs first.
  --verify                  Run --full and replay the translation proofs (Linux x86-64 or ARM64).
  -h, --help                Show this help.
USAGE
        exit 0
        ;;
    *)
        echo "unknown argument: $1" >&2
        echo "try: ./check.sh --help" >&2
        exit 2
        ;;
esac

cargo fmt --check
cargo check --workspace

if [ "$regen_examples" = true ]; then
    cargo run -- build examples/tickets.ag --out examples/build/tickets
    cargo run -- build examples/spawns.ag --out examples/build/spawns
    cargo run -- build examples/stones/app.ag --out examples/build/stones
    cargo run -- build examples/toy_chess/app.ag --out examples/build/toy_chess
    cargo run -- build examples/route_state_bodies.ag --out examples/build/route_state_bodies
    cargo run -- build examples/route_state_body_choice.ag --out examples/build/route_state_body_choice
    cargo run -- build examples/icc/token_asset.ag --out examples/build/icc_token_asset
    cargo run -- build examples/icc/minter.ag --out examples/build/icc_minter
    cargo run -- build examples/open_icc/agent.ag --out examples/build/open_icc_agent
    cargo run -- build examples/open_icc/core.ag --out examples/build/open_icc_core
fi

if command -v cargo-nextest >/dev/null 2>&1; then
    cargo nextest run --workspace
    cargo test --workspace --doc
else
    cargo test --workspace
fi
cargo clippy --workspace --all-targets -- -D warnings
git diff --check

if [ "$verify_translation" = true ]; then
    ./crates/argent-validator/verification/verify.sh
fi
