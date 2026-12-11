//! `spock fmt -`'s verdict without the rest of the CLI: formats the `.spock` file on standard
//! input to standard output, exits 0 if it parses and 150 if it doesn't, with the diagnostic
//! on standard error. The tree-sitter grammar's acceptance gate
//! (editors/tree-sitter-spock/scripts/acceptance.mjs) runs it as `--spock`, so CI builds only
//! this crate; any arguments, such as the `fmt -` the gate passes, are ignored.

use std::io::{self, Read, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut source = String::new();
    if let Err(error) = io::stdin().read_to_string(&mut source) {
        eprintln!("error: reading standard input: {error}");
        return ExitCode::from(2);
    }
    match spock_syntax::format(&source) {
        Ok(formatted) => {
            if io::stdout().write_all(formatted.as_bytes()).is_err() {
                return ExitCode::from(2);
            }
            ExitCode::SUCCESS
        }
        Err(diagnostic) => {
            eprintln!("error: {}", diagnostic.message);
            ExitCode::from(150)
        }
    }
}
