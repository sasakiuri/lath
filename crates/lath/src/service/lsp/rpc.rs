//! One UTF-8 JSON object per byte-counted LSP message. A broken frame
//! boundary terminates the transport. A bad body leaves the next frame intact.
use super::super::wire;
use serde::de::{self, Deserialize, MapAccess, SeqAccess, Visitor};
use serde_json::{json, Map, Value};
use std::{
    fmt,
    io::{self, BufRead, Read, Write},
};

pub(super) const LIMIT: usize = 32 * 1024 * 1024;
const HEADER: u64 = 8192;

pub(super) fn read(input: &mut impl BufRead) -> io::Result<Option<Value>> {
    let mut header = input.take(HEADER);
    let mut length = None;
    let mut first = true;
    let mut encoding = false;
    let bad = || io::Error::new(io::ErrorKind::InvalidData, "Invalid LSP header");
    loop {
        let mut line = String::new();
        if header.read_line(&mut line)? == 0 && first {
            return Ok(None);
        }
        first = false;
        let line = line.strip_suffix("\r\n").ok_or_else(bad)?;
        if line.is_empty() {
            break;
        }
        let (key, value) = line.split_once(':').ok_or_else(bad)?;
        if !line.is_ascii() || key.is_empty() || key.chars().any(char::is_whitespace) {
            return Err(bad());
        }
        let value = value.trim();
        if key.eq_ignore_ascii_case("content-length") {
            if length.is_some() || !value.bytes().all(|c| c.is_ascii_digit()) {
                return Err(bad());
            }
            length = Some(value.parse::<usize>().map_err(|_| bad())?);
        } else if key.eq_ignore_ascii_case("content-type") {
            if encoding {
                return Err(bad());
            }
            encoding = true;
            for attribute in value.split(';').skip(1) {
                if let Some((key, content)) = attribute.split_once('=') {
                    if key.trim().eq_ignore_ascii_case("charset")
                        && !matches!(
                            content.trim().to_ascii_lowercase().as_str(),
                            "utf-8" | "utf8"
                        )
                    {
                        return Err(bad());
                    }
                }
            }
        }
    }
    let n = length.filter(|&n| n <= LIMIT).ok_or_else(bad)?;
    let mut body = vec![0; n];
    input.read_exact(&mut body)?;
    // Null is never a valid LSP packet. Keep parse failure distinct from
    // an invalid (but syntactically well-formed) request.
    Ok(Some(match serde_json::from_slice::<Packet>(&body) {
        Ok(Packet(Value::Null)) => json!([]),
        Ok(Packet(v)) => v,
        Err(_) => Value::Null,
    }))
}

pub(super) fn write(output: &mut impl Write, value: &Value) -> io::Result<()> {
    let mut body = wire::encode(value, LIMIT + 1)?
        .ok_or_else(|| io::Error::from(io::ErrorKind::FileTooLarge))?;
    body.pop(); // the JSON Lines encoder appends LF
    write!(output, "Content-Length: {}\r\n\r\n", body.len())?;
    output.write_all(&body)?;
    output.flush()
}

pub(super) fn response(id: &Value, result: Value) -> Value {
    json!({"jsonrpc":"2.0","id":id,"result":result})
}

pub(super) fn error(id: &Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
}

pub(super) fn notify(method: &str, params: Value) -> Value {
    json!({"jsonrpc":"2.0","method":method,"params":params})
}

pub(super) fn valid_id(value: &Value) -> bool {
    value.is_string() || value.as_i64().is_some_and(|n| i32::try_from(n).is_ok())
}

// Reject duplicate keys at every depth, especially in change ranges,
// document versions and cancellation IDs. LSP permits signed integers and
// decimals in client capabilities, unlike the private Lean transport.
struct Packet(Value);

impl<'de> Deserialize<'de> for Packet {
    fn deserialize<D: de::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct Node;
        impl<'de> Visitor<'de> for Node {
            type Value = Packet;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("an LSP value")
            }
            fn visit_unit<E>(self) -> Result<Packet, E> {
                Ok(Packet(Value::Null))
            }
            fn visit_bool<E>(self, value: bool) -> Result<Packet, E> {
                Ok(Packet(value.into()))
            }
            fn visit_i64<E>(self, value: i64) -> Result<Packet, E> {
                Ok(Packet(value.into()))
            }
            fn visit_u64<E>(self, value: u64) -> Result<Packet, E> {
                Ok(Packet(value.into()))
            }
            fn visit_f64<E>(self, value: f64) -> Result<Packet, E> {
                Ok(Packet(value.into()))
            }
            fn visit_str<E>(self, value: &str) -> Result<Packet, E> {
                Ok(Packet(value.into()))
            }
            fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> Result<Packet, S::Error> {
                let mut list = vec![];
                while let Some(Packet(item)) = seq.next_element()? {
                    list.push(item);
                }
                Ok(Packet(Value::Array(list)))
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Packet, M::Error> {
                let mut object = Map::new();
                while let Some(key) = map.next_key::<String>()? {
                    if object.contains_key(&key) {
                        return Err(de::Error::custom("Duplicate LSP field"));
                    }
                    object.insert(key, map.next_value::<Packet>()?.0);
                }
                Ok(Packet(Value::Object(object)))
            }
        }
        de.deserialize_any(Node)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_lengths_and_recovery() {
        let value = response(&json!(-1), json!("ℕ 🦀"));
        let mut bytes = vec![];
        write(&mut bytes, &value).unwrap();
        let split = bytes.windows(4).position(|s| s == b"\r\n\r\n").unwrap();
        assert_eq!(
            &bytes[..split],
            format!("Content-Length: {}", bytes.len() - split - 4).as_bytes()
        );
        let duplicate = br#"{"params":{"id":1,"\u0069d":2}}"#;
        let mut stream = format!("content-length: {}\r\n\r\n", duplicate.len()).into_bytes();
        stream.extend_from_slice(duplicate);
        stream.extend(bytes);
        let mut input = &stream[..];
        assert_eq!(read(&mut input).unwrap(), Some(Value::Null));
        assert_eq!(read(&mut input).unwrap(), Some(value));
        assert_eq!(read(&mut input).unwrap(), None);
        for bad in [
            "Content-Length: 2\r\ncontent-length: 2\r\n\r\n{}",
            "Content-Length: 33554433\r\n\r\n",
            "Content-Length: 2\n\n{}",
            "Content-Length: 2\r\n\r\n{",
            "Content-Length: 2\r\nContent-Type: application/vscode-jsonrpc; charset=utf-16\r\n\r\n{}",
        ] {
            assert!(read(&mut bad.as_bytes()).is_err());
        }
    }
}
