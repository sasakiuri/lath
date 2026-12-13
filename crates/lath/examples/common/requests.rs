//! Public qualification client. A request contains only the original
//! manuscript, its unit and an integer work budget.
use lath_preview::worker::Worker;
use serde::{
    ser::{SerializeSeq, Serializer},
    Deserialize,
};
use serde_json::Value;
use std::{
    io::{self, Write},
    time::Duration,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    source: String,
    unit: String,
    budget: u16,
}

pub(super) fn run(
    compile: fn(&str, &str, u16) -> Value,
    verify: fn(&mut Worker, &str, &str, u16) -> Value,
) -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let live = match (args.next().as_deref(), args.next()) {
        (Some("verify"), None) => true,
        (Some("compile"), None) => false,
        _ => return Err(io::Error::other("expected compile or verify")),
    };
    let cases: Vec<Request> = serde_json::from_reader(io::stdin().lock())?;
    if cases.is_empty() {
        return Err(io::Error::other("empty batch"));
    }
    let mut worker = if live {
        Some(
            Worker::start(Duration::from_secs(180))
                .map_err(|e| io::Error::other(format!("{} {}", e.code, e.message)))?,
        )
    } else {
        None
    };
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut ser = serde_json::Serializer::new(&mut output);
    let mut results = ser.serialize_seq(Some(cases.len()))?;
    for item in cases {
        let report = match worker.as_mut() {
            Some(w) => verify(w, &item.source, &item.unit, item.budget),
            None => compile(&item.source, &item.unit, item.budget),
        };
        results.serialize_element(&report)?;
    }
    results.end()?;
    output.flush()
}
