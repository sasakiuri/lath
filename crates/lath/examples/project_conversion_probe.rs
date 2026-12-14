//! Qualification client for one locked package snapshot per operation.
//! The reference is a separately authored Lean manuscript, never an export.
use lath_preview::{lean_import, packages, project_conversion, worker::Worker, Error};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{io, path::PathBuf, time::Duration};

const REFERENCE: &str = include_str!("project_conversion/Expected.lean");

#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "lowercase", deny_unknown_fields)]
enum Request {
    Lock { root: PathBuf },
    Roundtrip { root: PathBuf },
    Compare { root: PathBuf, bundle: Value },
    Batch { root: PathBuf, bundles: Vec<Value> },
    Cancel { root: PathBuf },
    Unbound { root: PathBuf },
}

fn encode(response: Result<Value, Error>) -> Value {
    response.unwrap_or_else(|err| json!({"error":err}))
}

fn main() -> io::Result<()> {
    let request: Request = serde_json::from_reader(io::stdin().lock())?;
    let result = match request {
        Request::Lock { root } => encode(packages::build(&root, true)),
        Request::Unbound { root } => {
            let mut worker =
                Worker::start(Duration::from_secs(180)).map_err(|e| io::Error::other(e.message))?;
            encode(project_conversion::roundtrip(&root, &mut worker))
        }
        operation => {
            let mut worker = Worker::start_provisioned(Duration::from_secs(180))
                .map_err(|e| io::Error::other(e.message))?;
            match operation {
                Request::Roundtrip { root } => {
                    let mut report = encode(project_conversion::roundtrip(&root, &mut worker));
                    if report.get("error").is_none() {
                        report["reference"] =
                            lean_import::import(&mut worker, REFERENCE, "Independent");
                    }
                    report
                }
                Request::Compare { root, bundle } => {
                    encode(project_conversion::compare(&root, &mut worker, &bundle))
                }
                Request::Batch { root, bundles } => encode(
                    project_conversion::compare_many(&root, &mut worker, &bundles)
                        .map(|rows| Value::Array(rows.into_iter().map(encode).collect())),
                ),
                Request::Cancel { root } => {
                    worker.cancellation().cancel();
                    encode(project_conversion::roundtrip(&root, &mut worker))
                }
                Request::Lock { .. } | Request::Unbound { .. } => unreachable!(),
            }
        }
    };
    serde_json::to_writer(io::stdout().lock(), &result)?;
    Ok(())
}
