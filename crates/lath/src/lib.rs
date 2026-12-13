//! Experimental source tools. This crate never certifies a theorem.
pub mod definition;
mod evidence;
pub mod mir;
mod module_files;
pub mod modules;
pub mod parser;
pub mod search;
pub mod settings;
pub mod source;
pub mod term;
#[cfg(target_os = "linux")]
pub mod worker;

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
