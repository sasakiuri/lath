//! One-shot commands and process-scoped editor bindings.
use super::{packages, Call, Fault, Params, Session, METHODS};
use serde_json::Value;
use std::{collections::BTreeSet, io, path::PathBuf, sync::atomic::AtomicBool, time::Duration};

pub fn handles(command: &str) -> bool {
    METHODS.contains(&command)
        || matches!(
            command,
            "serve" | "editor" | "agent" | "to-lean" | "from-lean" | "lsp" | "dev" | "apply"
        )
}

struct Options {
    session: Session,
    params: Params,
    file: Option<PathBuf>,
    baseline: Option<(PathBuf, Value)>,
    json: bool,
    html: bool,
    stream: bool,
    output: Option<PathBuf>,
}

fn parse(args: &[String]) -> Result<Options, Fault> {
    let cmd = args
        .first()
        .ok_or_else(|| Fault::params("Missing command"))?
        .as_str();
    let stream = matches!(cmd, "serve" | "editor" | "agent");
    let mut args = args[1..].iter().map(String::as_str);
    let mut session = Session::default();
    let mut params = Params::default();
    let mut positions = Vec::new();
    let mut flags = BTreeSet::new();
    let mut against = None;
    let mut names = Vec::new();
    let mut output = None;
    while let Some(arg) = args.next() {
        if arg == "--" {
            positions.extend(args);
            break;
        }
        if !arg.starts_with('-') {
            positions.push(arg);
            continue;
        }
        if arg != "--lean-search" && !flags.insert(arg) {
            return Err(Fault::params("Duplicate option"));
        }
        let mut value = || {
            args.next()
                .ok_or_else(|| Fault::params(format!("Expected a value for {arg}")))
        };
        match arg {
            "--json" if !stream => (),
            "--html" if cmd == "doc" => (),
            "--check" if cmd == "format" => params.check = Some(true),
            "--root" if cmd != "capabilities" => session.root = Some(value()?.into()),
            "--protocol" if stream => {
                session.protocol = Some(match value()? {
                    "1" => 1,
                    "2" => 2,
                    _ => {
                        return Err(Fault::new(
                            "unsupported_version",
                            "Expected protocol 1 or 2",
                        ))
                    }
                })
            }
            "--timeout" if stream => {
                let seconds = value()?
                    .parse::<f64>()
                    .map_err(|_| Fault::params("Invalid timeout"))?;
                session.timeout = Duration::try_from_secs_f64(seconds)
                    .ok()
                    .filter(|t| !t.is_zero() && *t <= Duration::from_secs(3600))
                    .ok_or_else(|| Fault::params("Expected a timeout in (0,3600]"))?;
            }
            "--budget" if !stream && cmd != "capabilities" => {
                params.budget = Some(
                    value()?
                        .parse::<u16>()
                        .map_err(|_| Fault::params("Expected an integer search budget"))?,
                )
            }
            "--candidate" if cmd == "prove" => params.candidate_id = Some(value()?.to_owned()),
            "--revision" if matches!(cmd, "try" | "apply" | "prove" | "simplify") => {
                params.revision = Some(value()?.to_owned())
            }
            "--snapshot" if !stream && cmd != "capabilities" => {
                params.snapshot = Some(value()?.to_owned())
            }
            "--draft" if matches!(cmd, "try" | "apply") => params.draft = Some(true),
            "--output" if cmd == "doc" => output = Some(value()?.into()),
            "--explicit" if matches!(cmd, "from-lean" | "import") => params.explicit = true,
            "--against" if matches!(cmd, "verify" | "compare") => {
                against = Some(PathBuf::from(value()?))
            }
            "--expand" if cmd == "verify" => params.expand = Some(value()?.to_owned()),
            "--lean-search" if cmd == "verify" => names.push(value()?.to_owned()),
            "--backend" if matches!(cmd, "try" | "apply" | "verify" | "compare" | "roundtrip") => {
                if value()? != "worker" {
                    return Err(Fault::new(
                        "migration.backend",
                        "Use the pinned worker backend",
                    ));
                }
            }
            _ => return Err(Fault::params(format!("Unexpected option {arg}"))),
        }
    }
    let count = match cmd {
        "serve" | "editor" | "agent" | "capabilities" => 0,
        "inspect" | "search" | "explain" | "prove" | "simplify" => 3,
        "try" | "apply" => 4,
        _ => 1,
    };
    if positions.len() != count {
        return Err(Fault::params("Wrong number of positional arguments"));
    }
    if count >= 3 {
        params.declaration = Some(positions[1].to_owned());
        params.step = Some(positions[2].to_owned());
    }
    if count == 4 {
        params.replacement = Some(positions[3].to_owned());
    }
    let file = positions.first().map(PathBuf::from);
    if let Some(name) = positions.first() {
        params.infer_language(cmd, name.ends_with(".lean"));
    }
    if !names.is_empty() {
        params.search = Some(names);
    }
    let baseline = if let Some(path) = against {
        let (source, _, receipt) = packages::input(&path, None, params.budget)?;
        params.against = Some(source);
        params.baseline_lean = Some(path.extension().is_some_and(|e| e == "lean"));
        Some((path, receipt))
    } else {
        None
    };
    params.validate(cmd, true)?;
    // Include the actual no-search mode in the input receipt. Validate any
    // supplied budget first, even when explicit wording overrides it.
    if params.explicit {
        params.budget = Some(0);
    }
    Ok(Options {
        session,
        params,
        file,
        baseline,
        json: flags.contains("--json"),
        html: flags.contains("--html"),
        stream,
        output,
    })
}

fn check_baseline(p: &Params, baseline: Option<&(PathBuf, Value)>) -> Result<(), Fault> {
    if let Some((path, receipt)) = baseline {
        let (source, _, next) = packages::input(path, None, p.budget)?;
        if &next != receipt || Some(&source) != p.against.as_ref() {
            return Err(Fault::new(
                "edit.conflict",
                "The comparison source has changed",
            ));
        }
    }
    Ok(())
}

/// Explicit approval for a local file repair. The first argument must be
/// "apply". Supply the exact CLI arguments. Latch cancellation until return.
/// This library entry point does not install process signal handlers.
pub fn apply(args: &[String], cancelled: &AtomicBool) -> Value {
    let mut call = Call {
        command: "apply".into(),
        version: 2,
        ..Call::default()
    };
    if args.first().map(String::as_str) != Some("apply") {
        return super::diagnostics::envelope(&call, Err(Fault::params("Expected apply")));
    }
    let mut options = match parse(args) {
        Ok(options) => options,
        Err(error) => return super::diagnostics::envelope(&call, Err(error)),
    };
    let response = options.session.apply_file(
        &mut call,
        &options.params,
        options.file.as_deref().expect("validated apply file"),
        cancelled,
    );
    options.session.reply(&call, response)
}

/// The CLI and both streams call the same dispatcher. No error path falls
/// through to a legacy backend or a source-writing operation.
pub fn run(args: &[String]) -> u8 {
    let mut call = Call {
        command: args.first().cloned().unwrap_or_default(),
        version: 2,
        ..Call::default()
    };
    if matches!(call.command.as_str(), "lsp" | "dev") {
        return super::lsp::run(args);
    }
    if call.command == "apply" {
        let reply = match super::repair::Interrupts::install() {
            Ok(guard) => apply(args, guard.flag()),
            Err(error) => super::diagnostics::envelope(&call, Err(error)),
        };
        println!("{reply}");
        return reply["exitCode"].as_u64().unwrap_or(3) as u8;
    }
    if call.command == "ci" {
        match super::repair::Interrupts::install() {
            Ok(guard) => call.interrupts = Some(guard),
            Err(_) => {
                println!(
                    "{}",
                    super::diagnostics::envelope(
                        &call,
                        Err(Fault::unavailable(
                            "ci.cancelled",
                            "Cannot monitor CI cancellation"
                        ))
                    )
                );
                return 3;
            }
        }
    }
    let mut text = false;
    let reply = match parse(args) {
        Ok(mut options) => {
            if options.stream {
                return if options
                    .session
                    .serve(io::stdin().lock(), io::stdout().lock())
                    .is_ok()
                {
                    0
                } else {
                    3
                };
            }
            call.html = options.html;
            text = !options.json
                && (matches!(
                    call.command.as_str(),
                    "to-lean" | "from-lean" | "import" | "export" | "doc"
                ) || (call.command == "format" && options.params.check != Some(true)));
            let result = options
                .session
                .process(&mut call, &options.params, options.file.as_deref())
                .and_then(|result| {
                    check_baseline(&options.params, options.baseline.as_ref())?;
                    Ok(result)
                });
            let mut reply = options.session.reply(&call, result);
            if let Some(output) = &options.output {
                if reply["exitCode"] == 0 {
                    if let Err(fault) = super::article::publish(&mut reply, output) {
                        return print_failure(&call, fault);
                    }
                }
            }
            reply
        }
        Err(error) => super::diagnostics::envelope(&call, Err(error)),
    };
    let exit = reply["exitCode"].as_u64().unwrap_or(3) as u8;
    if call.command == "test"
        && !args
            .iter()
            .take_while(|s| *s != "--")
            .any(|s| s == "--json")
    {
        super::testing::print(&reply);
    } else if call.command == "lint"
        && !args
            .iter()
            .take_while(|s| *s != "--")
            .any(|s| s == "--json")
    {
        super::lint::print(&reply);
    } else if call.command == "simplify"
        && exit <= 1
        && reply["result"]["simplification"].is_object()
        && !args
            .iter()
            .take_while(|s| *s != "--")
            .any(|s| s == "--json")
    {
        let result = &reply["result"];
        let summary = &result["simplification"];
        println!("Goal  {}", summary["goal"].as_str().unwrap_or_default());
        if let Some(calculation) = result["diff"]["after"].as_str() {
            println!("\n{calculation}\n");
        }
        if let Some(goal) = summary["residual"].as_str() {
            let cause = match summary["status"].as_str() {
                Some("exhausted") => "step limit reached",
                Some("unchanged") => "both sides are already equal",
                _ => "no further identity applies",
            };
            println!("Remaining goal ({cause})  {goal}");
        } else if exit == 1 {
            println!("The calculation checks. Other goals remain open.");
        } else {
            println!("Proposed proof verified. Source unchanged.");
        }
    } else if text && exit == 0 {
        let field = match (call.command.as_str(), call.html) {
            ("doc", true) => "html",
            ("doc", false) => "tex",
            _ => "text",
        };
        print!("{}", reply["result"][field].as_str().unwrap_or_default());
    } else {
        println!("{reply}");
    }
    exit
}

fn print_failure(call: &Call, fault: Fault) -> u8 {
    let exit = fault.exit;
    println!("{}", super::diagnostics::envelope(call, Err(fault)));
    exit
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compatibility_flags() {
        let request =
            |args: &[&str]| parse(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        let opts = request(&[
            "verify",
            "Main.lath",
            "--budget",
            "0",
            "--backend",
            "worker",
            "--lean-search",
            "a",
            "--lean-search",
            "b",
            "--expand",
            "a",
            "--json",
        ])
        .unwrap();
        assert_eq!(opts.params.budget, Some(0));
        assert_eq!(opts.params.search.unwrap(), ["a", "b"]);
        assert_eq!(opts.params.expand.as_deref(), Some("a"));
        let trial = request(&[
            "try",
            "Main.lath",
            "a",
            "line:7",
            "x = x by reflexivity",
            "--revision",
            &"f".repeat(64),
            "--draft",
        ])
        .unwrap();
        assert_eq!(trial.params.draft, Some(true));
        assert_eq!(trial.params.step.as_deref(), Some("line:7"));
        assert!(
            request(&["from-lean", "Proof.lean", "--explicit"])
                .unwrap()
                .params
                .explicit
        );
        assert!(
            !request(&["from-lean", "Proof.lean"])
                .unwrap()
                .params
                .explicit
        );
        assert_eq!(
            request(&["from-lean", "Proof.lean", "--explicit", "--budget", "512"])
                .unwrap()
                .params
                .budget,
            Some(0)
        );
        assert!(request(&["from-lean", "Proof.lean", "--explicit", "--budget", "4097"]).is_err());
        assert!(request(&["serve", "--protocol", "1", "--timeout", "0.25"]).is_ok());
        for opts in [
            &["try", "Proof.lath", "a", "s1"][..],
            &["verify", "x", "--backend", "reference"],
            &["inspect", "x", "a", "s1", "--budget", "4097"],
            &["verify", "x", "--json", "--json"],
            &["editor", "--timeout", "NaN"],
            &["agent", "--timeout", "-1"],
            &["try", "x", "a", "s1", "x = x by reflexivity", "--apply"],
        ] {
            assert!(request(opts).is_err(), "{opts:?}");
        }
    }
}
