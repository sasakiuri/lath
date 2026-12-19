//! Public development client for section C compiler and lookup clocks.
//! Only the pinned public source is accepted. No operation verifies a proof.
use lath_preview::{derive, parser, search};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    io::{self, BufRead, Read, Write},
    time::Instant,
};

const SOURCE: &str = "4b9c5dbc9afb634d344b327badf4c4f82f2423fee33aac504fa35f6d8cfa8b5d";
const GOALS: &str = "4e26c9a9eda55bfc96672c3064e374a6a4ebcd806d45be34ce3b4bb29abe49f5";

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Report<T> {
    workload: String,
    serial: usize,
    source_sha256: &'static str,
    elapsed_ns: u128,
    result: T,
}

fn measure<T: Serialize>(
    output: &mut impl Write,
    workload: &str,
    serial: usize,
    operation: impl FnOnce() -> T,
) -> io::Result<()> {
    let start = Instant::now();
    let result = operation();
    let elapsed_ns = start.elapsed().as_nanos();
    let report = Report {
        workload: workload.to_string(),
        serial,
        source_sha256: if workload == "local" { GOALS } else { SOURCE },
        elapsed_ns,
        result,
    };
    serde_json::to_writer(&mut *output, &report)?;
    output.write_all(b"\n")?;
    output.flush()
}

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let workload = match (args.next().as_deref(), args.next()) {
        (Some("parse"), None) => "parse",
        (Some("compile"), None) => "compile",
        (Some("local"), None) => "local",
        _ => return Err(io::Error::other("Expected parse, compile or local")),
    };
    let mut input = io::stdin().lock();
    let (size, pin) = if workload == "local" {
        (12201, GOALS)
    } else {
        (8980, SOURCE)
    };
    let mut bytes = vec![0; size];
    input.read_exact(&mut bytes)?;
    let mut digest = String::with_capacity(64);
    for byte in Sha256::digest(&bytes) {
        use std::fmt::Write;
        write!(digest, "{byte:02x}").expect("writing to a string");
    }
    if digest != pin {
        return Err(io::Error::other("Changed public batch"));
    }
    let source = std::str::from_utf8(&bytes).map_err(io::Error::other)?;
    let queries: Vec<String> = if workload == "local" {
        let items: Vec<String> = serde_json::from_str(source)?;
        if items.len() != 100 {
            return Err(io::Error::other("Expected 100 typed goals"));
        }
        items
    } else {
        Vec::new()
    };
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut serial: usize = 0;
    while !input.fill_buf()?.is_empty() {
        let mut command = [0; 5];
        input.read_exact(&mut command)?;
        if &command != b"next\n" || serial > 100 {
            return Err(io::Error::other("Invalid sample request"));
        }
        if workload == "local" {
            let query = &queries[serial.saturating_sub(1)];
            measure(&mut output, workload, serial, || {
                search::search(query, "Public.Search", 1024)
            })?;
        } else if workload == "parse" {
            measure(&mut output, workload, serial, || {
                parser::parse(source, "document")
            })?;
        } else {
            measure(&mut output, workload, serial, || {
                derive::compile(source, "Batch.lath", 512)
            })?;
        }
        serial += 1;
    }
    if serial == 0 {
        return Err(io::Error::other("Missing warmup"));
    }
    Ok(())
}
