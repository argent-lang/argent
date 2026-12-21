//! Internal compiler subsystems from source syntax through generated products.
//!
//! Each child module owns one stage or shared representation of compilation.

pub(crate) mod app_graph;
pub(crate) mod codegen;
pub(crate) mod loader;
pub(crate) mod model;
pub(crate) mod naming;
pub(crate) mod resolve;
pub(crate) mod syntax;

/// Match the complete byte representation returned by VM SPK introspection.
fn versioned_p2sh_script(redeem_script: &[u8]) -> Vec<u8> {
    let spk = kaspa_txscript::pay_to_script_hash_script(redeem_script);
    spk.version().to_be_bytes().into_iter().chain(spk.script().iter().copied()).collect()
}
