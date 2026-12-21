# Migrating a vault

[Vault V1](vault_v1.ag) has a signed typed key-rotation entry and an open `upgrade` entry. [Vault V2](vault_v2.ag) is a separate, closed app with an owner and a counter. Its `advance` entry spends the migrated output using the new owner's transaction signature.

1. Build each source independently with `argentc build`. Use the V2 artifact to derive the P2SH script public key from the chosen owner and initial counter.
2. Hash the concatenation of the literal ASCII bytes `ArgentVault/upgrade/v1`, the V1 vault's 32-byte transaction ID in consensus byte order, its output index as an eight-byte little-endian integer, and the V2 script public key. Use BLAKE3. For the script public key, prepend the two-byte big-endian script version to the script bytes.
3. Sign that 32-byte digest with the V1 owner's Schnorr key. Pass the 64-byte data signature to `upgrade`.
4. Add an output with that exact script public key, the full V1 balance, and a `CovenantBinding` carrying the V1 input's transaction index and covenant ID. Use a separate fee-paying input.

The [VM test](../../src/builder/tests/open_lineage.rs) builds V1 before V2 and verifies that a raw script handoff and a typed `actor_output` produce the same transaction. It then spends the resulting output with V2. See [open lineage](../../docs/open-lineage.md) for the compiler and artifact rules.
