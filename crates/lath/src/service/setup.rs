//! CLI-only package operations and offline installation checks. Only the
//! original package service can publish a manifest or a lock.
use super::{diagnostics, packages, sha256, Call, Fault, Session};
use crate::{package_environment, Error};
use serde_json::{json, Value};
use std::path::Path;

const USAGE: &str = "expected init DIR [--name NAME] or build DIR [--lock]";

enum Command<'a> {
    Init(&'a Path, Option<&'a str>),
    Build(&'a Path, bool),
    Doctor(Option<&'a Path>),
}

fn parse(args: &[String]) -> Result<Command<'_>, Fault> {
    let mut options = args.iter().map(String::as_str);
    let command = options.next().unwrap_or_default();
    let usage = || {
        Fault::params(match command {
            "doctor" => "expected doctor [DIR] [--json]",
            "init" | "build" => USAGE,
            _ => "Unknown or missing command",
        })
    };
    let mut path = None;
    let mut name = None;
    let mut refresh = false;
    let mut json = false;
    while let Some(arg) = options.next() {
        match arg {
            "--lock" if command == "build" && !refresh => refresh = true,
            "--name" if command == "init" && name.is_none() => {
                name = Some(
                    options
                        .next()
                        .filter(|v| *v != "--json")
                        .ok_or_else(usage)?,
                )
            }
            "--json" if !json => json = true,
            dir if !dir.starts_with('-') && path.is_none() => path = Some(Path::new(dir)),
            _ => return Err(usage()),
        }
    }
    match command {
        "init" => Ok(Command::Init(path.ok_or_else(usage)?, name)),
        "build" => Ok(Command::Build(path.ok_or_else(usage)?, refresh)),
        "doctor" => Ok(Command::Doctor(path)),
        _ => Err(usage()),
    }
}

// Keep the exact pre-v2 package receipts and usage error for callers
// without --json. Neither framing changes the underlying package operation.
pub fn legacy(args: &[String]) -> Result<Value, Error> {
    match parse(args) {
        Ok(Command::Init(path, name)) => packages::init(path, name),
        Ok(Command::Build(path, refresh)) => packages::build(path, refresh),
        _ => Err(Error::new(0, USAGE)),
    }
}

fn missing() -> Fault {
    Fault::unavailable("evidence.missing", "Incomplete package receipt")
}

fn digest(value: &Value) -> String {
    sha256(value.to_string().as_bytes())
}

fn hash(value: &Value) -> bool {
    value.as_str().is_some_and(|text| {
        text.len() == 64
            && text
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    })
}

// Empty projects have no manuscript revisions. The metadata still exists,
// and both digests came from the same held capture as the operation.
fn identity(record: &Value) -> Result<Value, Fault> {
    let revisions = record["revisions"].as_object().ok_or_else(missing)?;
    if ![
        "manifestSha256",
        "lockSha256",
        "snapshot",
        "environmentSha256",
    ]
    .iter()
    .all(|key| hash(&record[*key]))
        || !revisions.values().all(hash)
    {
        return Err(missing());
    }
    let files = if revisions.is_empty() {
        json!({"lath.toml":record["manifestSha256"],"lath.lock":record["lockSha256"]})
    } else {
        record["revisions"].clone()
    };
    Ok(json!({"snapshot":record["snapshot"],"revisions":files}))
}

fn build_receipt(call: &mut Call, mut record: Value) -> Result<Value, Fault> {
    // The P02 digest covers the linked build, before init adds paths
    // and before the v2 wrapper adds revision and diagnostics.
    let fields = record.as_object_mut().ok_or_else(missing)?;
    let snapshot = fields.remove("snapshot").ok_or_else(missing)?;
    let paths = fields.remove("paths");
    if snapshot != digest(&record) {
        return Err(missing());
    }
    record["snapshot"] = snapshot;
    if let Some(created) = paths {
        record["paths"] = created;
    }
    let order = record["order"].as_array().ok_or_else(missing)?;
    let modules = record["modules"].as_array().ok_or_else(missing)?;
    let artifacts = record["artifacts"].as_array().ok_or_else(missing)?;
    if record["version"] != 1
        || record["complete"] != true
        || record["verified"] != false
        || record["proofState"] != "unchecked"
        || !record["inputs"].is_object()
        || !record["settings"].is_object()
        || record["settingsSha256"] != digest(&record["settings"])
        || record["lock"]["version"] != 1
        || !record["lock"]["packages"].is_array()
        || !record["lock"]["environment"].is_object()
        || record["lock"]["root"]["settingsSha256"] != record["settingsSha256"]
        || record["lock"]["root"]["manifestSha256"] != record["manifestSha256"]
        || record["lockSha256"] != sha256(format!("{}\n", record["lock"]).as_bytes())
        || record["environmentSha256"] != digest(&record["lock"]["environment"])
        || (call.command == "init" && record["paths"] != json!(["lath.toml", "lath.lock"]))
        || order.len() != modules.len()
        || modules.len() != artifacts.len()
        || modules.iter().enumerate().any(|(i, row)| {
            !order[i].is_string()
                || row["name"] != order[i]
                || !row["declarations"].is_array()
                || !hash(&row["revision"])
                || row["path"]
                    .as_str()
                    .and_then(|path| record["revisions"].get(path))
                    != Some(&row["revision"])
                || artifacts[i]["module"] != order[i]
                || artifacts[i]["sha256"] != digest(row)
        })
    {
        return Err(missing());
    }
    call.receipt = identity(&record)?;
    record["revision"] = record["snapshot"].clone();
    record["diagnostics"] = json!([]);
    Ok(record)
}

fn package_error(error: Error) -> Fault {
    match error.message.split_once(':').map(|pair| pair.0) {
        Some("project.exists") => Fault::new("project.exists", error.message),
        Some("package.write") => Fault::unavailable("package.write", error.message),
        Some("package.recovery") => Fault::unavailable("package.recovery", error.message),
        _ => error.into(),
    }
}

fn doctor(session: &mut Session, call: &mut Call, path: Option<&Path>) -> Result<Value, Fault> {
    let capture = || {
        path.map(|dir| packages::project_input(dir, None, None))
            .transpose()
    };
    let held = capture()?;
    let pins = package_environment::pins()?;
    let environment = digest(&pins);
    let project = held.as_ref().map(|(_, receipt)| receipt);
    if let Some(receipt) = project {
        if receipt["environmentSha256"] != environment || receipt["mode"] != "project" {
            return Err(missing());
        }
        call.receipt = identity(receipt)?;
    }

    // Authenticate the exact executable and imports, then perform a real
    // protocol handshake. Session::reply checks the live lease once more.
    let backend = session
        .worker()?
        .capabilities()
        .map_err(|error| Fault::unavailable("backend.unavailable", error.message))?;
    if capture()? != held {
        return Err(Fault::new(
            "package.changed",
            "Project changed during the installation check",
        ));
    }
    let revision =
        project.map_or_else(|| json!(environment), |receipt| receipt["snapshot"].clone());
    Ok(
        json!({"state":"ready","verified":false,"revision":revision,"diagnostics":[],
        "platform":pins["platform"],"environment":pins,"environmentSha256":environment,
        "backend":backend,"project":project}),
    )
}

fn call(command: &str) -> Call {
    Call {
        command: command.to_owned(),
        version: 2,
        ..Call::default()
    }
}

/// Report undecodable CLI arguments without authorizing any operation.
pub fn invalid_arguments(command: &str) -> Value {
    diagnostics::envelope(
        &call(command),
        Err(Fault::params("Expected UTF-8 arguments")),
    )
}

/// Process a one-shot setup command. No JSON Lines request can select a
/// local path, create a project or request a lock refresh.
pub fn run(args: &[String]) -> Value {
    let mut call = call(args.first().map_or("", String::as_str));
    let mut session = Session::default();
    let outcome = parse(args).and_then(|cmd| match cmd {
        Command::Doctor(path) => doctor(&mut session, &mut call, path),
        Command::Init(path, name) => build_receipt(
            &mut call,
            packages::init(path, name).map_err(package_error)?,
        ),
        Command::Build(path, refresh) => build_receipt(
            &mut call,
            packages::build(path, refresh).map_err(package_error)?,
        ),
    });
    session.reply(&call, outcome)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_invocations() {
        for args in [
            &[][..],
            &["unknown", "--json"],
            &["doctor", "--lock"],
            &["doctor", "A", "B"],
            &["init", "--json"],
            &["init", "DIR", "--name", "--json"],
            &["init", "DIR", "--lock"],
            &["build", "DIR", "--name", "A"],
            &["build", "DIR", "--lock", "--lock"],
            &["build", "DIR", "--json", "--json"],
        ] {
            let reply = run(&args.iter().map(|v| v.to_string()).collect::<Vec<_>>());
            assert_eq!(reply["exitCode"], 2);
            assert_eq!(reply["version"], 2);
            assert_eq!(reply["error"]["code"], "invalid_params");
            assert_eq!(reply["diagnostics"][0]["code"], "invalid_params");
            assert!(reply["result"].is_null() && reply["snapshot"].is_null());
            assert!(reply["identityReason"].is_string());
        }
        assert_eq!(invalid_arguments("build")["exitCode"], 2);
        assert!(matches!(
            parse(&["doctor".into()]),
            Ok(Command::Doctor(None))
        ));
        assert_eq!(
            package_error(Error::new(0, "project.exists: guard")).code,
            "project.exists"
        );
        assert_eq!(
            package_error(Error::new(0, "package.environment: absent")).exit,
            3
        );
    }

    #[test]
    fn metadata_identity() {
        let mut receipt = json!({"revisions":{},"snapshot":sha256(b"project"),
            "manifestSha256":sha256(b"manifest"),"lockSha256":sha256(b"lock"),
            "environmentSha256":sha256(b"environment")});
        let files = identity(&receipt).unwrap()["revisions"].clone();
        assert_eq!(
            files,
            json!({"lath.toml":sha256(b"manifest"),"lath.lock":sha256(b"lock")})
        );
        receipt["revisions"]["Main.lath"] = json!(sha256(b"source"));
        assert_eq!(
            identity(&receipt).unwrap()["revisions"],
            receipt["revisions"]
        );
        for field in [
            "snapshot",
            "manifestSha256",
            "lockSha256",
            "environmentSha256",
            "revisions",
        ] {
            let mut bad = receipt.clone();
            bad[field] = Value::Null;
            assert_eq!(identity(&bad).unwrap_err().exit, 3);
        }
        receipt["revisions"]["Main.lath"] = json!("missing");
        assert!(identity(&receipt).is_err());
    }

    #[test]
    fn complete_build_evidence() {
        let settings = json!({"budget":512});
        let module = json!({"name":"Study.Main","path":"Main.lath",
            "declarations":[],"revision":sha256(b"document")});
        let lock = json!({"version":1,"environment":{"platform":"linux-x86_64-gnu"},
            "packages":[],"root":{"manifestSha256":sha256(b"manifest"),"settingsSha256":digest(&settings)}});
        let mut record = json!({"version":1,"verified":false,"proofState":"unchecked","complete":true,
            "inputs":{},"settings":settings,"settingsSha256":digest(&settings),
            "lock":lock,"manifestSha256":lock["root"]["manifestSha256"],
            "lockSha256":sha256(format!("{lock}\n").as_bytes()),
            "environmentSha256":digest(&lock["environment"]),"revisions":{"Main.lath":sha256(b"document")},
            "order":["Study.Main"],"modules":[module],"artifacts":[{"module":"Study.Main","sha256":digest(&module)}]});
        let seal = |v: &mut Value| {
            v["snapshot"] = json!(digest(v));
            v["paths"] = json!(["lath.toml", "lath.lock"]);
        };
        let mut good = record.clone();
        seal(&mut good);
        let mut request = call("init");
        let result = build_receipt(&mut request, good.clone()).unwrap();
        assert_eq!(result["revision"], good["snapshot"]);
        assert_eq!(request.receipt["revisions"], good["revisions"]);
        assert_eq!(result["verified"], false);
        good["revisions"]["Main.lath"] = json!(sha256(b"changed"));
        assert!(build_receipt(&mut call("init"), good).is_err());
        for key in [
            "verified",
            "proofState",
            "settings",
            "inputs",
            "complete",
            "modules",
            "artifacts",
            "order",
            "lock",
        ] {
            let mut broken = record.clone();
            broken.as_object_mut().unwrap().remove(key);
            seal(&mut broken);
            assert_eq!(
                build_receipt(&mut call("init"), broken).unwrap_err().exit,
                3
            );
        }
        record["artifacts"][0]["sha256"] = json!(sha256(b"other"));
        seal(&mut record);
        assert!(build_receipt(&mut call("init"), record).is_err());
    }
}
