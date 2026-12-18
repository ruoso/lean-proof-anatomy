//! Name-independent, content-addressed analysis of lean4export dumps.
//! The `lcas` binary is the command-line front end; `lcas-viz` uses the
//! graph modules directly.

pub mod bridge;
pub mod canon;
pub mod classify;
pub mod concepts;
pub mod closure;
pub mod dom;
pub mod fanout;
pub mod flow;
pub mod graph;
pub mod hash;
pub mod locate;
pub mod nodes;
pub mod parse;
pub mod permute;
pub mod report;
pub mod store;
#[cfg(test)]
mod tests;
