//! Probe the development library. Only the explicit lock operation writes.
//! No cached verdict, external command or executable code in the protocol.

#[cfg(feature = "distribution")]
fn main() {
    eprintln!("This probe requires the development library");
    std::process::exit(2);
}

#[cfg(not(feature = "distribution"))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    use lath_preview::{incremental::project::Project, packages, Error};
    use serde_json::json;
    use std::{
        io::{self, BufRead, Write},
        path::Path,
        time::{Duration, Instant},
    };

    let args = std::env::args().collect::<Vec<_>>();
    let [_, mode, path] = &args[..] else {
        return Err("Expected lock, serial or resident and a project root".into());
    };
    let root = Path::new(path);
    let failure = |e: Error| format!("{} at byte {}", e.message, e.offset);
    let timeout = Duration::from_secs(600);
    let mut session = match mode.as_str() {
        "lock" => {
            println!("{}", packages::build(root, true).map_err(failure)?);
            return Ok(());
        }
        "serial" => None,
        "resident" => Some(Project::start(timeout).map_err(failure)?),
        _ => return Err("Unknown operation".into()),
    };
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    for (n, line) in io::stdin().lock().lines().enumerate() {
        if n > 100 || line? != n.to_string() || (session.is_none() && n != 0) {
            return Err("Invalid project measurement sequence".into());
        }
        let start = Instant::now();
        let report = match &mut session {
            None => Project::serial(root, timeout),
            Some(worker) => worker.check(root),
        }
        .map_err(failure)?;
        let elapsed = start.elapsed().as_nanos();
        let header = json!({"index":n, "mode":mode, "elapsedNs":elapsed,
            "linked":report.linked, "reused":report.reused, "invalidated":report.invalidated});
        writeln!(stdout, "{header}")?;
        for row in report.claims() {
            stdout.write_all(row)?;
            stdout.write_all(b"\n")?;
        }
        writeln!(stdout, "{}", json!({"end":n}))?;
        stdout.flush()?;
    }
    Ok(())
}
