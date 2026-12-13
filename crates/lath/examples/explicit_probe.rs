//! Public differential probe. The caller supplies Lath sources only.

use lath_preview::{explicit, worker::Worker};
use serde::ser::{SerializeSeq, Serializer};
use std::io::{self, Write};
use std::time::Duration;

fn main() -> io::Result<()> {
    let sources: Vec<String> = serde_json::from_reader(io::stdin().lock())?;
    if sources.is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "empty batch"));
    }
    let mut worker = Worker::start(Duration::from_secs(180))
        .map_err(|err| io::Error::other(format!("{}: {}", err.code, err.message)))?;
    // Stream the full checked graphs, including transitive dependencies.
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut serializer = serde_json::Serializer::new(&mut output);
    let mut batch = serializer.serialize_seq(Some(sources.len()))?;
    for (i, source) in sources.iter().enumerate() {
        let report = explicit::verify(&mut worker, source, &format!("Public.Explicit{i}"));
        batch.serialize_element(&report)?;
    }
    batch.end()?;
    output.flush()
}
