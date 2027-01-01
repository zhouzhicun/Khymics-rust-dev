//! Headless IL2CPP metadata, native analysis and C#-style recovery.
#![forbid(unsafe_code)]

pub mod arm64;
pub mod emit;
pub mod export;
mod fold;
pub mod graph;
mod guard;
mod helpers;
mod infer;
pub mod input;
mod layout;
pub mod metadata;
pub mod model;
mod named;
pub mod native;
pub mod regress;
mod semantic;
mod specialize;
mod stack;
mod structure;
mod usage;

#[cfg(test)]
mod pipeline_tests;
