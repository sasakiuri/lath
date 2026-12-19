// The public project benchmark needs exactly the ordinary per-claim check.
// Only previously verified dependencies are admissible in this client.
#[cfg(not(feature = "distribution"))]
pub(crate) fn verify_one(
    worker: &mut Worker,
    declarations: &[Declaration],
    index: usize,
    previous: &BTreeMap<String, Value>,
    budget: u16,
    prefix: &str,
) -> Result<Value, Error> {
    let mut row = initial(declarations, index, previous);
    if row["state"] == "unchecked" {
        check(&mut row, Some(worker), declarations, index, budget, prefix);
    }
    if row["state"] != "verified" || row["verified"] != true {
        return Err(Error::new(
            declarations[index].source[0],
            format!(
                "incremental.claim: {} {} {}",
                declarations[index].id, row["state"], row["diagnostics"]
            ),
        ));
    }
    Ok(row)
}
