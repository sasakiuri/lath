//! Editor and agent streams accept source data only. Decode from the actual
//! wire twice: preserve an available ID even when typed parameters fail,
//! and reject duplicate keys before a map can silently overwrite a field.
use super::{Call, Fault, Session, LEGACY, METHODS};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    io::{self, BufRead, Read, Write},
};

const FRAME: usize = 32 * 1024 * 1024;

// Never build or write a partial oversized JSON line. Leave room for LF.
struct Frame {
    bytes: Vec<u8>,
    limit: usize,
}

impl Write for Frame {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() >= self.limit.saturating_sub(self.bytes.len()) {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(super) fn encode(value: &Value, limit: usize) -> io::Result<Option<Vec<u8>>> {
    let mut frame = Frame {
        bytes: Vec::new(),
        limit,
    };
    match serde_json::to_writer(&mut frame, value) {
        Ok(()) => {
            frame.bytes.push(b'\n');
            Ok(Some(frame.bytes))
        }
        Err(e) if e.io_error_kind() == Some(io::ErrorKind::FileTooLarge) => Ok(None),
        Err(e) => Err(e.into()),
    }
}

#[derive(Default, Deserialize)]
#[serde(default, rename_all = "camelCase", deny_unknown_fields)]
pub(super) struct Params {
    // The conversion preview is a CLI-only operation.
    #[serde(skip)]
    pub explicit: bool,
    pub source: Option<String>,
    pub unit: Option<String>,
    pub revision: Option<String>,
    pub snapshot: Option<String>,
    pub budget: Option<u16>,
    pub lean: Option<bool>,
    pub declaration: Option<String>,
    pub step: Option<String>,
    pub candidate_id: Option<String>,
    pub replacement: Option<String>,
    pub draft: Option<bool>,
    pub check: Option<bool>,
    pub against: Option<String>,
    pub baseline_lean: Option<bool>,
    pub expand: Option<String>,
    pub search: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct Envelope {
    #[serde(default)]
    id: Value,
    #[serde(default)]
    version: Value,
    #[serde(default)]
    method: Value,
    #[serde(default)]
    params: Value,
    #[serde(flatten)]
    other: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
struct Body {
    params: Params,
}

impl Params {
    pub fn infer_language(&mut self, method: &str, lean_extension: bool) {
        if matches!(
            method,
            "ir" | "verify" | "compare" | "roundtrip" | "from-lean" | "to-lean"
        ) {
            self.lean
                .get_or_insert(lean_extension || method == "from-lean");
        }
    }

    pub fn validate(&self, method: &str, cli: bool) -> Result<(), Fault> {
        let trial = method == "try" || (cli && method == "apply");
        let targeted = trial
            || matches!(
                method,
                "inspect" | "search" | "explain" | "prove" | "simplify"
            );
        let compare = matches!(method, "verify" | "compare");
        let invalid = self.budget.is_some_and(|b| b > 4096)
            || !cli && method != "capabilities" && self.source.is_none()
            || self.candidate_id.is_some() && method != "prove"
            || [&self.revision, &self.snapshot, &self.candidate_id]
                .into_iter()
                .flatten()
                .any(|s| {
                    s.len() != 64
                        || !s
                            .bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                })
            || self.lean.is_some()
                && !matches!(
                    method,
                    "ir" | "verify" | "compare" | "roundtrip" | "from-lean" | "to-lean"
                )
            || self.declaration.is_some() != targeted
            || self.step.is_some() != targeted
            || self.replacement.is_some() != trial
            || self.draft.is_some() && !trial
            || self.check.is_some() && method != "format"
            || trial && (!cli || method == "apply") && self.revision.is_none()
            || self.against.is_some() && !compare
            || self.against.is_none() && (method == "compare" || self.baseline_lean.is_some())
            || (self.expand.is_some() || self.search.is_some()) && method != "verify"
            || self
                .search
                .iter()
                .flatten()
                .any(|s| s.trim().is_empty() || s.contains('\0'))
            || [&self.declaration, &self.step, &self.expand]
                .into_iter()
                .flatten()
                .any(|s| s.trim().is_empty() || s.contains('\0'));
        if invalid {
            return Err(Fault::params("Missing or incompatible method parameters"));
        }
        Ok(())
    }
}

impl Session {
    fn decode(&self, line: &[u8], call: &mut Call) -> Result<Params, Fault> {
        let packet: Envelope = serde_json::from_slice(line).map_err(|e| {
            if e.is_data() {
                Fault::new("invalid_request", "Invalid or duplicate request fields")
            } else {
                Fault::new("parse_error", "Invalid JSON")
            }
        })?;
        if line
            .iter()
            .find(|b| !b.is_ascii_whitespace())
            .is_none_or(|&b| b != b'{')
        {
            return Err(Fault::new("invalid_request", "Expected a request object"));
        }
        let v = packet.version.as_u64();
        if self.protocol.is_none() && v == Some(1) {
            call.version = 1;
        }
        if packet.id.as_i64().is_none() {
            return Err(Fault::new(
                "invalid_request",
                "Expected an integer request ID",
            ));
        }
        call.id = packet.id;
        if v != Some(call.version.into()) {
            return Err(Fault::new(
                "unsupported_version",
                "Unexpected service protocol version",
            ));
        }
        if !packet.other.is_empty() {
            return Err(Fault::new("invalid_request", "Unexpected request fields"));
        }
        let method = packet
            .method
            .as_str()
            .ok_or_else(|| Fault::params("Missing method"))?;
        let allowed = if call.version == 1 { LEGACY } else { METHODS };
        if !allowed.contains(&method) {
            return Err(Fault::new("method_not_found", "Unsupported Lath request"));
        }
        call.command = method.to_owned();
        let fields = packet
            .params
            .as_object()
            .ok_or_else(|| Fault::params("Expected a parameter object"))?;
        if fields.values().any(Value::is_null)
            || call.version == 1
                && (fields.contains_key("unit")
                    || fields.contains_key("snapshot")
                    || fields.contains_key("draft")
                    || (fields.contains_key("revision") && call.command != "try"))
            || call.command == "capabilities" && !fields.is_empty()
        {
            return Err(Fault::params("Unexpected or null method parameter"));
        }
        let Body { mut params } =
            serde_json::from_slice(line).map_err(|e| Fault::params(e.to_string()))?;
        if call.version == 2 {
            let lean = params.unit.as_deref().is_some_and(|s| s.ends_with(".lean"));
            params.infer_language(&call.command, lean);
        }
        params.validate(&call.command, false)?;
        Ok(params)
    }

    /// Process one editor or agent request, retaining no manuscript state.
    pub fn request(&mut self, line: &[u8]) -> Value {
        let mut call = Call {
            version: self.protocol.unwrap_or(2),
            ..Call::default()
        };
        let result = if line.len() > FRAME {
            Err(Fault::new(
                "invalid_request",
                "Request exceeds the frame limit",
            ))
        } else {
            self.decode(line, &mut call)
                .and_then(|p| self.process(&mut call, &p, None))
        };
        self.reply(&call, result)
    }

    fn frame(&mut self, mut reply: Value, limit: usize) -> io::Result<Vec<u8>> {
        if let Some(bytes) = encode(&reply, limit)? {
            return Ok(bytes);
        }
        self.worker.take();
        let mut call = Call {
            version: if reply["version"] == 1 { 1 } else { 2 },
            id: json!(reply["id"].as_i64()),
            command: reply["command"]
                .as_str()
                .filter(|m| METHODS.contains(m))
                .unwrap_or_default()
                .to_owned(),
            ..Call::default()
        };
        if reply["snapshot"].is_string() && reply["revisions"].is_object() {
            call.receipt = json!({});
            call.receipt["snapshot"] = reply["snapshot"].take();
            call.receipt["revisions"] = reply["revisions"].take();
        }
        drop(reply);
        let error = |message| Err(Fault::unavailable("response.limit", message));
        let response = self.reply(&call, error("Response exceeds the frame limit"));
        if let Some(bytes) = encode(&response, limit)? {
            return Ok(bytes);
        }
        // A revision map is atomic. Never return only the files that fit.
        call.receipt = Value::Null;
        let response = self.reply(
            &call,
            error("Response and complete revision map exceed the frame limit"),
        );
        encode(&response, limit)?.ok_or(io::ErrorKind::FileTooLarge.into())
    }

    pub(super) fn serve(
        &mut self,
        mut input: impl BufRead,
        mut output: impl Write,
    ) -> io::Result<()> {
        loop {
            let mut bytes = Vec::new();
            let size = (&mut input)
                .take((FRAME + 1) as u64)
                .read_until(b'\n', &mut bytes)?;
            if size == 0 {
                return Ok(());
            }
            if size > FRAME && !bytes.ends_with(b"\n") {
                input.skip_until(b'\n')?;
            }
            let reply = self.request(&bytes);
            let encoded = self.frame(reply, FRAME)?;
            output.write_all(&encoded)?;
            output.flush()?;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_requests() {
        let session = Session::default();
        let decode = |raw: &str| {
            let mut call = Call {
                version: 2,
                ..Call::default()
            };
            session.decode(raw.as_bytes(), &mut call)
        };
        for raw in [
            r#"{"version":2,"id":7,"method":"inspect","params":{"source":"A","declaration":"d"}}"#,
            r#"{"version":2,"id":7,"method":"search","params":{"source":"A","step":"s1"}}"#,
            r#"{"version":2,"id":7,"method":"verify","params":{"source":"A","budget":false}}"#,
            r#"{"version":2,"id":7,"method":"verify","params":{"source":"A","sour\u0063e":"B"}}"#,
            r#"{"version":2,"id":7,"method":"ir","params":{"source":"A","lean":null}}"#,
            r#"{"version":2,"id":7,"method":"ir","params":{"source":"A","proof":true}}"#,
            r#"{"version":2,"id":7,"method":"ir","params":["A"]}"#,
            r#"{"version":2,"id":false,"method":"ir","params":{"source":"A"}}"#,
            r#"{"version":2,"id":1,"id":7,"method":"capabilities","params":{}}"#,
            r#"{"version":2,"id":1,"method":"capabilities","params":{"source":""}}"#,
            r#"{"version":2,"id":1,"method":"verify","params":{"source":"X","search":[0]}}"#,
            r#"{"version":2,"id":1,"method":"compare","params":{"source":"X"}}"#,
            r#"{"version":2,"id":1,"method":"ir","params":{"revision":"broken","source":"X"}}"#,
            r#"{"version":2,"id":1,"method":"roundtrip","params":{"explicit":true,"source":"X"}}"#,
            r#"{"version":2,"id":1,"method":"ir","params":{}}"#,
            r#"{"version":2,"id":1,"method":"try","params":{"source":"A","declaration":"d","step":"s1","replacement":"B"}}"#,
            r#"{"version":1,"id":1,"method":"ir","params":{"source":"A","unit":"x"}}"#,
        ] {
            assert!(decode(raw).is_err(), "{raw}");
        }
        assert!(decode(r#"{"version":2,"id":-2,"method":"ir","params":{"source":"α"}}"#).is_ok());
        for method in ["ir", "roundtrip", "verify", "compare"] {
            let mut request = serde_json::json!({"version":2,"id":1,"method":method,
                "params":{"unit":"successor.lean","source":"theorem goal"}});
            if method == "compare" {
                request["params"]["against"] = Value::String("theorem original".into());
            }
            if method == "verify" {
                request["params"]["search"] = serde_json::json!(["goal"]);
            }
            assert_eq!(decode(&request.to_string()).unwrap().lean, Some(true));
            request["params"]["lean"] = Value::Bool(false);
            assert_eq!(decode(&request.to_string()).unwrap().lean, Some(false));
        }
        let mut out = Vec::new();
        let mut v1 = Session {
            protocol: Some(1),
            ..Session::default()
        };
        v1.serve(
            &b"{\n{\"version\":2,\"id\":9,\"method\":\"ir\",\"params\":{}}\n"[..],
            &mut out,
        )
        .unwrap();
        let lines = std::str::from_utf8(&out)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(lines[0]["error"]["code"], "parse_error");
        assert_eq!(lines[1]["error"]["code"], "unsupported_version");
        assert_eq!(lines[1]["id"], 9);

        let large = "λ".repeat(2048);
        let mut session = Session::default();
        let mut limited = |record| {
            let bytes = session.frame(record, 1024).unwrap();
            assert!(bytes.len() <= 1024 && bytes.ends_with(b"\n"));
            serde_json::from_slice::<Value>(&bytes).unwrap()
        };
        let mut reply = json!({"version":2,"id":i64::MIN,"command":"verify",
            "snapshot":"a".repeat(64),"revisions":{"Proof.lath":"b".repeat(64)},"result":{"proof":large}});
        let limit = limited(reply.clone());
        for field in ["id", "command", "snapshot", "revisions"] {
            assert_eq!(limit[field], reply[field]);
        }
        assert_eq!(limit["error"]["code"], "response.limit");
        assert_eq!(limit["exitCode"], 3);
        assert!(limit["result"].is_null());
        reply["id"] = json!(large);
        reply["command"] = json!(large);
        reply["revisions"][&large] = json!("c".repeat(64));
        let oversized = limited(reply);
        assert!(oversized["snapshot"].is_null() && oversized["revisions"].is_null());
        assert!(oversized["identityReason"]
            .as_str()
            .unwrap()
            .contains("revision map"));
        assert!(oversized["id"].is_null());
        let legacy = limited(json!({"version":1,"id":9,"result":large}));
        assert_eq!(legacy["version"], 1);
        assert_eq!(legacy["error"]["code"], "response.limit");
        assert_eq!(encode(&json!("a"), 4).unwrap().unwrap(), b"\"a\"\n");
        assert!(encode(&json!("a"), 3).unwrap().is_none());
    }
}
