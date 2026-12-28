use crate::ast::Program;

/// Return the index in declaration order of the sole entrypoint with this name.
pub fn unique<A: Program>(a: &A, contract: &A::Contract, name: &[u8]) -> Option<usize> {
    let funcs = a.funcs(contract);
    let mut found = None;
    let mut i = 0;
    while i < funcs.len() {
        let f = &funcs[i];
        if a.entrypoint(f) && a.func_name(f) == name {
            match found {
                Some(_) => return None,
                None => found = Some(i),
            }
        }
        i += 1;
    }
    found
}

/// Count all entrypoint declarations, including those with repeated names.
pub fn count<A: Program>(a: &A, contract: &A::Contract) -> usize {
    let funcs = a.funcs(contract);
    let mut total = 0;
    let mut i = 0;
    while i < funcs.len() {
        if a.entrypoint(&funcs[i]) {
            total += 1;
        }
        i += 1;
    }
    total
}
