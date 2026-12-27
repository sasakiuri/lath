//! Qualification client. The explicit lock operation and renderer run
//! in the same executable. Only the former can write a project file.
use lath_preview::{packages, paper, worker::Worker};
use serde::Deserialize;
use serde_json::json;
use std::{io, path::PathBuf, time::Duration};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    root: PathBuf,
    approvals: Vec<(String, String)>,
}

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let mode = args
        .next()
        .ok_or_else(|| io::Error::other("expected operation"))?;
    if args.next().is_some() {
        return Err(io::Error::other("unexpected argument"));
    }
    let req: Request = serde_json::from_reader(io::stdin().lock())?;
    let approvals: Vec<_> = req
        .approvals
        .iter()
        .map(|(r, n)| (r.as_str(), n.as_str()))
        .collect();
    let render = if mode.starts_with("html-") {
        paper::render_html
    } else {
        paper::render
    };
    let operation = mode.strip_prefix("html-").unwrap_or(&mode);
    let result = match operation {
        "lock" if mode == "lock" && approvals.is_empty() => packages::build(&req.root, true),
        "render" | "cancel" | "unbound" => {
            let start = if operation == "unbound" {
                Worker::start
            } else {
                Worker::start_provisioned
            };
            let mut worker =
                start(Duration::from_secs(180)).map_err(|e| io::Error::other(e.message))?;
            if operation == "cancel" {
                worker.cancellation().cancel();
            }
            render(&req.root, Some(&mut worker), &approvals)
        }
        "offline" => render(&req.root, None, &approvals),
        _ => return Err(io::Error::other("invalid operation")),
    };
    let value =
        result.unwrap_or_else(|err| json!({"error":{"offset":err.offset,"message":err.message}}));
    serde_json::to_writer(io::stdout().lock(), &value)?;
    Ok(())
}
