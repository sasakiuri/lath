//! Experimental source tools with explicit proof replay on the pinned Linux backend.
#[cfg(target_os = "linux")]
mod baseline;
mod closure;
#[cfg(target_os = "linux")]
pub mod completion;
#[cfg(target_os = "linux")]
pub mod conversion;
#[cfg(target_os = "linux")]
mod core_compare;
#[cfg(target_os = "linux")]
pub mod correspondence;
pub mod definition;
#[cfg(target_os = "linux")]
pub mod derive;
mod evidence;
#[cfg(target_os = "linux")]
pub mod explicit;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod formatter;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod incremental;
#[cfg(all(test, feature = "qualification", target_os = "linux"))]
mod isolation;
#[cfg(target_os = "linux")]
pub mod lean_import;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod lint;
pub mod mir;
mod module_files;
pub mod modules;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod package_environment;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod packages;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod paper;
pub mod parser;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod project_conversion;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
#[path = "project_conversion/tests.rs"]
mod project_replay_tests;
#[cfg(all(test, target_os = "linux"))]
#[path = "conversion/reading_tests.rs"]
mod reading_tests;
pub use mir::premises;
pub mod search;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod service;
pub mod settings;
pub mod source;
#[cfg(target_os = "linux")]
mod target_mir;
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
