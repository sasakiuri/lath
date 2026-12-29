//! Command entry point. All offsets refer to the original UTF-8 input.
use lath_preview::{definition::Definition, parser, source, term, Error};
use serde_json::{json, Value};
use std::io::{self, Read};
use std::process::ExitCode;
use std::time::Instant;

fn describe(result: Result<term::Expr, Error>) -> Value {
    match result {
        Ok(expr) => json!({"text": expr.to_string(), "expr": expr}),
        Err(error) => json!({"error": error}),
    }
}

fn run(command: &str, input: &str) -> Result<Value, Error> {
    let line = input
        .strip_suffix("\r\n")
        .or_else(|| input.strip_suffix('\n'))
        .unwrap_or(input);
    match command {
        "search-batch" => {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Query {
                source: String,
                unit: String,
                budget: u16,
            }
            let queries: Vec<Query> =
                serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
            let reports: Result<Vec<_>, _> = queries
                .iter()
                .map(|query| lath_preview::search::search(&query.source, &query.unit, query.budget))
                .collect();
            Ok(Value::Array(reports?))
        }
        "modules" => {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Project {
                root: std::path::PathBuf,
                files: Vec<String>,
            }
            if !input.trim_start().starts_with('{') {
                return Err(Error::new(0, "expected a module request object"));
            }
            let project: Project =
                serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
            lath_preview::modules::resolve(&project.root, &project.files)
        }
        "explicit-arguments" => lath_preview::mir::explicit::compile(input),
        "library-proof" => lath_preview::mir::library::compile(input),
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        "library-search" => lath_preview::mir::library::search(input),
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        "library-cite" => lath_preview::mir::library::cite(input),
        "library-import" => lath_preview::mir::library::recover(input),
        "resolve" => lath_preview::mir::resolve(input, "Main"),
        "resolve-batch" => {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Document {
                source: String,
                unit: String,
            }
            let docs: Vec<Document> =
                serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
            let reports: Result<Vec<_>, _> = docs
                .iter()
                .map(|doc| lath_preview::mir::resolve(&doc.source, &doc.unit))
                .collect();
            Ok(Value::Array(reports?))
        }
        "syntax" => serde_json::to_value(parser::parse(input, "document")?)
            .map_err(|e| Error::new(0, e.to_string())),
        "syntax-batch" => {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Request {
                source: String,
                production: String,
            }
            let requests: Vec<Request> =
                serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
            let trees: Result<Vec<_>, _> = requests
                .iter()
                .map(|item| parser::parse(&item.source, &item.production))
                .collect();
            serde_json::to_value(trees?).map_err(|e| Error::new(0, e.to_string()))
        }
        "settings" | "project" => {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Request {
                target: std::path::PathBuf,
                root: Option<std::path::PathBuf>,
                budget: Option<u16>,
            }
            if !input.trim_start().starts_with('{') {
                return Err(Error::new(
                    0,
                    format!("expected a {command} request object"),
                ));
            }
            let request: Request =
                serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
            if command == "project" {
                #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
                return lath_preview::packages::resolve(
                    &request.target,
                    request.root.as_deref(),
                    request.budget,
                );
                #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
                return Err(Error::new(0, "package.environment: unsupported platform"));
            }
            let config = lath_preview::settings::resolve(
                &request.target,
                request.root.as_deref(),
                request.budget,
            )?;
            serde_json::to_value(config).map_err(|e| Error::new(0, e.to_string()))
        }
        "definition" | "request" => {
            let def = Definition::parse(line)?;
            if command == "request" {
                return Ok(def.request());
            }
            Ok(json!({"version":1,"declaration":def.declaration(),"verified":false}))
        }
        "tokens" => Ok(json!({"version": 1, "tokens": source::lex(input)?})),
        "term" => Ok(describe(term::parse(line))),
        "batch" => {
            let texts: Vec<String> = serde_json::from_str(input)
                .map_err(|_| Error::new(0, "expected a JSON array of expression strings"))?;
            let start = Instant::now();
            let parsed: Vec<_> = texts.iter().map(|s| term::parse(s)).collect();
            let elapsed = start.elapsed().as_nanos();
            let results: Vec<_> = parsed.into_iter().map(describe).collect();
            Ok(json!({"version": 1, "results": results, "parseNs": elapsed}))
        }
        _ => Err(Error::new(
            0,
            concat!(
                "expected tokens, syntax, syntax-batch, resolve, resolve-batch, ",
                "search-batch, modules, explicit-arguments, library-proof, library-import, library-search, library-cite, term, batch, ",
                "definition, request, settings, project, init or build"
            ),
        )),
    }
}

fn probe(command: &str) -> bool {
    matches!(
        command,
        "tokens"
            | "syntax"
            | "syntax-batch"
            | "explicit-arguments"
            | "library-proof"
            | "library-import"
            | "library-search"
            | "library-cite"
            | "resolve"
            | "resolve-batch"
            | "search-batch"
            | "modules"
            | "term"
            | "batch"
            | "definition"
            | "request"
            | "settings"
            | "project"
    )
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn response(reply: Value) -> ExitCode {
    println!("{reply}");
    ExitCode::from(reply["exitCode"].as_u64().unwrap_or(3) as u8)
}

fn arguments() -> Result<Vec<String>, Error> {
    std::env::args_os()
        .skip(1)
        .map(|a| {
            a.into_string()
                .map_err(|_| Error::new(0, "expected UTF-8 arguments"))
        })
        .collect()
}

fn dispatch(args: &[String]) -> Result<Value, Error> {
    let command = args.first().map_or("", String::as_str);
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    if matches!(command, "init" | "build") {
        return lath_preview::service::setup::legacy(args);
    }
    if command == "project" && args.len() > 1 && args[1..] != ["--json"] {
        return Err(Error::new(0, "expected project [--json]"));
    }
    if !probe(command) {
        return Err(Error::new(0, "Unknown or missing command"));
    }
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|_| Error::new(0, "expected UTF-8 input"))?;
    run(command, &input)
}

#[cfg(feature = "distribution")]
const HELP: &str = "Usage: lath COMMAND [ARGUMENTS] [--json]

Project      init build doctor
Manuscript   check verify format lint test ir audit ci doc
Proof step   inspect search prove explain simplify try apply
Exchange     import export roundtrip
Services     serve lsp dev

Start with lath doctor --json or lath verify Main.lath --json.
For read-only project checks use lath ci DIR --json.
Use lath serve --protocol 2 for JSON Lines.";

fn main() -> ExitCode {
    let args = arguments();
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    match &args {
        Ok(argv) => {
            #[cfg(feature = "distribution")]
            if let [flag] = argv.as_slice() {
                match flag.as_str() {
                    "--help" | "-h" => {
                        println!("{HELP}");
                        return ExitCode::SUCCESS;
                    }
                    "--version" => {
                        println!("lath {}", env!("CARGO_PKG_VERSION"));
                        return ExitCode::SUCCESS;
                    }
                    _ => {}
                }
            }
            let command = argv.first().map_or("", String::as_str);
            let legacy = matches!(command, "init" | "build") && !argv.iter().any(|a| a == "--json");
            if !legacy && !probe(command) {
                if lath_preview::service::handles(command) {
                    return ExitCode::from(lath_preview::service::run(argv));
                }
                return response(lath_preview::service::setup::run(argv));
            }
        }
        Err(_) => {
            let command = std::env::args_os()
                .nth(1)
                .and_then(|s| s.into_string().ok())
                .unwrap_or_default();
            if command == "doctor" || std::env::args_os().skip(1).any(|arg| arg == "--json") {
                return response(lath_preview::service::setup::invalid_arguments(&command));
            }
        }
    }
    let result = args
        .and_then(|argv| dispatch(&argv))
        .unwrap_or_else(|error| json!({"error":error}));
    println!("{result}");
    if result["error"]["message"]
        .as_str()
        .is_some_and(|s| s.starts_with("package.environment:"))
    {
        ExitCode::from(3)
    } else if result.get("error").is_some() || result.get("complete") == Some(&Value::Bool(false)) {
        ExitCode::from(2)
    } else {
        ExitCode::SUCCESS
    }
}
