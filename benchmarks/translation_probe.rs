//! One reviewed pair. All conversions must complete their live replay.
use lath_preview::{conversion::natural, translation_clock as clock, worker::Worker};
use serde_json::json;
use std::{
    io::{self, BufRead, Read, Write},
    time::Duration,
};

const LATH: &str = include_str!("../../../examples/larger.lath");
const LEAN: &str = include_str!("../../../examples/larger.lean");

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let job = match (args.next().as_deref(), args.next()) {
        (Some("forward"), None) => "forward",
        (Some("reverse"), None) => "reverse",
        _ => return Err(io::Error::other("Expected forward or reverse")),
    };
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut worker =
        Worker::start(Duration::from_secs(600)).map_err(|e| io::Error::other(format!("{e:?}")))?;
    let mut serial = 0;
    while !input.fill_buf()?.is_empty() {
        let mut command = [0; 5];
        input.read_exact(&mut command)?;
        if &command != b"next\n" || serial > 100 {
            return Err(io::Error::other("Invalid conversion request"));
        }
        clock::mark("start");
        let report = if job == "forward" {
            natural::from_lath(&mut worker, LATH, "larger.lath", 512)
        } else {
            natural::from_lean(&mut worker, LEAN, "larger.lean", 512)
        };
        clock::mark("end");
        let events = clock::take();
        let frame = json!({"serial":serial, "workload":job, "events":events, "report":report});
        serde_json::to_writer(&mut output, &frame)?;
        output.write_all(b"\n")?;
        output.flush()?;
        serial += 1;
    }
    worker.close();
    if serial == 0 {
        return Err(io::Error::other("Missing warmup"));
    }
    Ok(())
}
