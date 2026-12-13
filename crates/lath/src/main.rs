//! Narrow frontend preview. All offsets refer to the original UTF-8 input.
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
        "settings" => {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Request {
                target: std::path::PathBuf,
                root: Option<std::path::PathBuf>,
                budget: Option<u16>,
            }
            if !input.trim_start().starts_with('{') {
                return Err(Error::new(0, "expected a settings request object"));
            }
            let request: Request =
                serde_json::from_str(input).map_err(|e| Error::new(0, e.to_string()))?;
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
                "search-batch, modules, term, batch, definition, request or settings"
            ),
        )),
    }
}

fn main() -> ExitCode {
    let mut input = String::new();
    let result = io::stdin()
        .read_to_string(&mut input)
        .map_err(|_| Error::new(0, "expected UTF-8 input"))
        .and_then(|_| run(&std::env::args().nth(1).unwrap_or_default(), &input))
        .unwrap_or_else(|error| json!({"error":error}));
    println!("{result}");
    if result.get("error").is_some() || result.get("complete") == Some(&Value::Bool(false)) {
        ExitCode::from(2)
    } else {
        ExitCode::SUCCESS
    }
}
