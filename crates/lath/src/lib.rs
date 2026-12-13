//! Experimental source tools. This crate never certifies a theorem.
pub mod definition;
pub mod settings;
pub mod source;
pub mod term;

#[derive(Debug, serde::Serialize)]
pub struct Error {
    pub offset: usize,
    pub message: String,
}

impl Error {
    pub fn new(offset: usize, message: impl Into<String>) -> Self {
        Self {
            offset,
            message: message.into(),
        }
    }
}
