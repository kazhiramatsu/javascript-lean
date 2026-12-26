mod bench;
mod diff;
mod inputs;
mod lean;
mod report;
mod suite;

use inputs::Snapshot;
use lean::Build;
use report::Report;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{env, path::Path, process::ExitCode, time::Duration};

const PROFILE: &str = "pure-bigint-v1";
const MAX_BUDGET: u32 = 512;
const HELP: &str = "\
js-proof verify MODULE.mjs --spec CONTRACT.json [--bundle DIR] [--budget STEPS]
js-proof replay DIR [--source MODULE.mjs --spec CONTRACT.json]
js-proof suite --manifest examples/cases.json [--json]
js-proof diff --suite bigint --seed 17
js-proof bench MODULE.mjs --spec CONTRACT.json [--iterations 20]
Options: --timeout-ms N (each child, default 90000), --json (default)
Exit: 0 proved, 1 checked counterexample, 2 unsupported, unknown or error";

fn sha256(text: &str) -> String {
    format!("{:x}", Sha256::digest(text.as_bytes()))
}

#[derive(Debug, Serialize, Deserialize)]
struct Error {
    code: String,
    message: String,
}

impl Error {
    fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}

impl From<std::io::Error> for Error {
    fn from(error: std::io::Error) -> Self {
        Self::new("io-error", error.to_string())
    }
}

impl From<serde_json::Error> for Error {
    fn from(error: serde_json::Error) -> Self {
        Self::new("invalid-data", error.to_string())
    }
}

type Result<T> = std::result::Result<T, Error>;

fn argument(args: &mut Vec<String>, name: &str) -> Result<Option<String>> {
    let Some(i) = args.iter().position(|s| s == name) else {
        return Ok(None);
    };
    if i + 1 == args.len() || args[i + 1].starts_with("--") {
        return Err(Error::new("usage", format!("missing value for {name}")));
    }
    Ok(args.drain(i..i + 2).nth(1))
}

fn number(args: &mut Vec<String>, name: &str, default: u32, min: u32, max: u32) -> Result<u32> {
    let Some(s) = argument(args, name)? else {
        return Ok(default);
    };
    s.parse()
        .ok()
        .filter(|n| (min..=max).contains(n))
        .ok_or_else(|| Error::new("usage", format!("{name} must be in {min}..={max}")))
}

fn single_path(args: &[String]) -> Result<&Path> {
    match args {
        [path] if !path.starts_with("--") => Ok(path.as_ref()),
        _ => Err(Error::new("usage", HELP)),
    }
}

fn dispatch(command: &str, mut args: Vec<String>) -> Result<Report> {
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    match command {
        "bench" => {
            let count = number(&mut args, "--iterations", 20, 1, 1000)?;
            let spec = argument(&mut args, "--spec")?.ok_or_else(|| Error::new("usage", HELP))?;
            let source = single_path(&args)?;
            bench::run(&Build::new(timeout)?, source, spec.as_ref(), count)
        }
        "diff" => {
            let seed = number(&mut args, "--seed", 17, 0, u32::MAX)?;
            if argument(&mut args, "--suite")?.as_deref() != Some("bigint") || !args.is_empty() {
                return Err(Error::new("usage", HELP));
            }
            diff::run(&Build::new(timeout)?, seed)
        }
        "suite" => {
            let manifest =
                argument(&mut args, "--manifest")?.ok_or_else(|| Error::new("usage", HELP))?;
            if !args.is_empty() {
                return Err(Error::new("usage", HELP));
            }
            suite::run(manifest.as_ref(), timeout)
        }
        "verify" => {
            let spec = argument(&mut args, "--spec")?.ok_or_else(|| Error::new("usage", HELP))?;
            let bundle = argument(&mut args, "--bundle")?;
            let budget = number(&mut args, "--budget", 128, 0, MAX_BUDGET)?;
            let output = bundle.as_deref().map(Path::new);
            let input = Snapshot::for_bundle(single_path(&args)?, spec.as_ref(), output)?;
            report::verify(&Build::new(timeout)?, &input, &input.module, budget, output)
        }
        "replay" => {
            let source = argument(&mut args, "--source")?;
            let spec = argument(&mut args, "--spec")?;
            let overrides = match (&source, &spec) {
                (Some(m), Some(s)) => Some((m.as_ref(), s.as_ref())),
                (None, None) => None,
                _ => return Err(Error::new("usage", HELP)),
            };
            let (input, tickets, digest) = inputs::load(single_path(&args)?, overrides)?;
            report::replay(
                &Build::new(timeout)?,
                &input,
                &input.module,
                &tickets,
                &digest,
            )
        }
        _ => Err(Error::new("usage", HELP)),
    }
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let cmd = args.next().unwrap_or_default();
    if matches!(cmd.as_str(), "help" | "--help" | "-h") {
        println!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let report = dispatch(&cmd, args.collect()).unwrap_or_else(report::failed);
    println!("{}", serde_json::to_string_pretty(&report.json).unwrap());
    ExitCode::from(report.code)
}

#[cfg(test)]
mod acceptance;
