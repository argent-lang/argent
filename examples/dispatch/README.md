# Typed dynamic dispatch

[Pair](pair.ag) uses the [SwapFee interface](fee.ag) from either
[Flat](flat.ag) or [Imbalance](imbalance.ag). It compiles once and each instance
stores its trusted provider as a `cov_id`. The swap reads the quote with
`fees::SwapFee::quote(self.fees_id, reserves, a_to_b, amount)`. The tests use a
40 bps cap with quotes of 30 and 45 bps. Every swap requires a positive amount
and a quote between zero and the cap. The tests also spend the flat provider's
admin, sibling and delegate entries and verify the empty first push on each
path. A full pool needs to authenticate reserves, enforce balances and define
provider lifecycle rules.

[OutputLog](output_log.ag) reads a [CairoOutput](output.ag) statement from a
synthetic [Receipt](receipt.ag). The example starts from an existing receipt
UTXO whose state contains the certified digest and a designated caller ID.
The receipt checks that the target participates and accepts only the
`cairo` profile and the certified digest. The same statement can be read by
another application in the transaction. Proof generation and proof-backed
receipt issuance precede this spend and are outside this fixture.

Compose a serving input using the entry name, its ordinary arguments, and the
proposed public statement. The service entry's ABI supplies the method schema.

```rust
use argent::artifact::{ArtifactValue, dispatch::DispatchStatement};
use argent::builder::{EntryCall, args, state};

let service_entry = EntryCall::new("settle")
    .args(args![7])
    .statement(DispatchStatement::new(
        vec![
            ArtifactValue::Object(state! { a: 1_000, b: -500 }),
            true.into(),
            100.into(),
        ],
        30,
    ));
```

The caller supplies its ordinary swap arguments. It reads the statement
from the first input with the provider's covenant ID. That input serves
as the group leader, and any same-ID peers use the canonical empty first
push. When a statement depends on the assembled transaction, use
`.statement_with(|tx, input_index| ...)` to
return a `DispatchStatement` for the serving input. Use `ArtifactBundle` to
compose co-spends from separately loaded artifacts, then `TxBuilder::build`
to assemble the transaction and run every input in the Kaspa VM.

```sh
cargo run -- build examples/dispatch/pair.ag --out /tmp/argent-pair
cargo run -- build examples/dispatch/flat.ag --out /tmp/argent-flat
cargo run -- build examples/dispatch/imbalance.ag --out /tmp/argent-imbalance
cargo run -- build examples/dispatch/output_log.ag --out /tmp/argent-log
cargo run -- build examples/dispatch/receipt.ag --out /tmp/argent-receipt
cargo run -- inspect /tmp/argent-flat
cargo test --test dynamic_dispatch -- --nocapture
```

The two-input synthetic receipt co-spend uses 745 estimated serialized bytes
and 2,578 Script units with Silverscript 1.0.3 and Kaspa 2.3.0. The reader uses
1,106 units and the receipt uses 1,472 units. The integration test reports
these measurements and also runs a three-input spend with a second caller.

See the generated [caller](sil/Pair.sil), [provider](sil/Flat.sil) and
[receipt](sil/Receipt.sil) contracts and the [wire specification](../../docs/icc-semantics.md#typed-dispatch).
