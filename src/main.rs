mod bench;
mod descent;
mod diagnostics;
mod diff;
mod flow;
mod inputs;
mod lean;
mod linked;
mod modules;
mod package_manifest;
mod profile;
mod report;
mod suite;
mod values;
mod whole_file;

use inputs::Snapshot;
use lean::Build;
use profile::Profile;
use report::Report;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{env, path::Path, process::ExitCode, time::Duration};

const PROFILE: &str = "pure-bigint-v1";
const MAX_BUDGET: u32 = 512;
const HELP: &str = "\
js-proof verify MODULE --spec CONTRACT.json [--bundle DIR] [--budget STEPS]
js-proof replay DIR [--source MODULE --spec CONTRACT.json]
js-proof suite --manifest examples/cases.json [--json]
js-proof diff --suite bigint --seed 17
js-proof bench MODULE --spec CONTRACT.json [--iterations 20]
js-proof values verify MODULE --spec CONTRACT.json [--bundle DIR] [--budget STEPS]
js-proof values replay DIR [--source MODULE --spec CONTRACT.json]
js-proof values suite --manifest examples/value-cases.json [--json]
js-proof values bench MODULE --spec CONTRACT.json [--iterations 20]
js-proof descent verify MODULE --spec CONTRACT.json [--bundle DIR]
js-proof descent replay DIR [--source MODULE --spec CONTRACT.json]
js-proof descent suite --manifest examples/descent-cases.json [--json]
js-proof descent bench MODULE --spec CONTRACT.json [--iterations 20]
js-proof linked verify ENTRY CONTRACT [MODULE CONTRACT ...] [--bundle DIR] [--budget STEPS]
js-proof linked replay DIR [--source ENTRY CONTRACT [MODULE CONTRACT ...]]
The linked profile checks exported entry calls at their declared arities and kinds.
A map contract requires a standard dense array, original map and default species.
Direct third-party calls into dependencies are outside this guarantee.
js-proof artifact verify OUTPUT CONTRACT [--bundle DIR] [--budget STEPS]
js-proof artifact replay DIR [--source OUTPUT CONTRACT]
Verify the exact .js or .mjs emitted as a single self-contained ES module.
js-proof package verify ROOT [--emitted OUTPUT [--subpath KEY]] [--bundle DIR] [--budget STEPS]
js-proof package replay DIR [--source ROOT [--emitted OUTPUT [--subpath KEY]]]
Verify all public paths of a dependency-free ESM directory and every internal function.
Each .js or .mjs file needs an adjacent <filename>.contract.json.
--emitted verifies the selected export route (default .) against a separate ESM output.
js-proof modules verify ENTRY [DEPENDENCY ...] [--bundle DIR]
js-proof modules replay DIR [--source ENTRY [DEPENDENCY ...]]
The modules profile checks a closed synchronous graph with Test262 assertions.
ENTRY is .js or .mjs. A .json dependency requires an explicit JSON import attribute.
js-proof flow parse MODULE [--with SIBLING ...] [--timeout-ms N] [--json]
Parse strict Flow source and resolve explicit siblings without running a proof or the JavaScript.
js-proof flow infer MODULE [--timeout-ms N] [--json]
js-proof flow init MODULE [--with SIBLING ...] --out FILE.lean [--timeout-ms N] [--json]
js-proof flow check [--integers] MODULE [--with SIBLING ...] --trusted-proof FILE.lean [--timeout-ms N] [--json]
js-proof flow partial [--integers] MODULE [--with SIBLING ...] --trusted-proof FILE.lean [--timeout-ms N] [--json]
js-proof flow refute [--integers] MODULE [--with SIBLING ...] --trusted-proof FILE.lean [--timeout-ms N] [--json]
js-proof flow batch [--integers] MODULE [--with SIBLING ...] --trusted-proof FILE.lean [MODULE ...]
                    [--timeout-ms N] [--json]
Infer proves BigInt expression behavior. --integers enables these rules for single-module proofs.
Batch checks independent files using one fresh model build.
Flow treats .js and .mjs as strict modules. Init creates a new template without proving it.
Flow refute checks an admissible counterexample and returns exit code 1 when confirmed.
Flow partial checks every reachable request and completed result. It does not require termination.
Flow check, partial, refute and batch execute trusted Lean source with your permissions, without a sandbox.
Never supply untrusted code or proof bundles.
For contract profiles MODULE accepts .mjs and .js with an explicit strict-module contract.
The contract selects ES module semantics independently of package.json.
Options: --timeout-ms N (each child, default 90000)
Use --human for source excerpts with underlines or --json for machine-readable output.
Interactive terminals use --human by default. Redirection defaults to --json.
Diagnostics use English regardless of locale. --lean-details includes internal proof diagnostics.
Exit: 0 requested check, parse or initialization succeeded, 1 checked counterexample, 2 unsupported, unknown or error";

fn sha256(text: &str) -> String {
    format!("{:x}", Sha256::digest(text.as_bytes()))
}

#[derive(Debug, Serialize, Deserialize)]
struct Error {
    code: String,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    location: Option<Box<diagnostics::Span>>,
    #[serde(rename = "sourceModule", skip_serializing_if = "Option::is_none")]
    source_module: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    related: Option<Box<diagnostics::Span>>,
    #[serde(rename = "leanDetails", skip_serializing_if = "Option::is_none")]
    lean_details: Option<String>,
}

impl Error {
    fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            location: None,
            source_module: None,
            related: None,
            lean_details: None,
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

fn dispatch(profile: Profile, command: &str, mut args: Vec<String>) -> Result<Report> {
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
            bench::run(
                profile,
                &profile.build(timeout)?,
                source,
                spec.as_ref(),
                count,
            )
        }
        "diff" if profile == Profile::BigInt => {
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
            suite::run(profile, manifest.as_ref(), timeout)
        }
        "verify" => {
            let spec = argument(&mut args, "--spec")?.ok_or_else(|| Error::new("usage", HELP))?;
            let bundle = argument(&mut args, "--bundle")?;
            let budget = if args.iter().any(|arg| arg == "--budget") {
                if profile == Profile::Descent {
                    return Err(Error::new(
                        "usage",
                        "descent has a depth-dependent cost and accepts no uniform --budget",
                    ));
                }
                Some(number(&mut args, "--budget", 128, 0, MAX_BUDGET)?)
            } else {
                None
            };
            let output = bundle.as_deref().map(Path::new);
            let input = Snapshot::for_bundle(single_path(&args)?, spec.as_ref(), output)?;
            let mut report = profile.verify(
                &profile.build(timeout)?,
                &input,
                &input.module,
                budget,
                output,
            )?;
            diagnostics::single(&mut report.json, &input);
            Ok(report)
        }
        "replay" => {
            let source = argument(&mut args, "--source")?;
            let spec = argument(&mut args, "--spec")?;
            let overrides = match (&source, &spec) {
                (Some(m), Some(s)) => Some((m.as_ref(), s.as_ref())),
                (None, None) => None,
                _ => return Err(Error::new("usage", HELP)),
            };
            let (input, tickets, digest) = profile.load(single_path(&args)?, overrides)?;
            let mut report = profile.replay(
                &profile.build(timeout)?,
                &input,
                &input.module,
                &tickets,
                &digest,
            )?;
            diagnostics::single(&mut report.json, &input);
            Ok(report)
        }
        _ => Err(Error::new("usage", HELP)),
    }
}

fn main() -> ExitCode {
    let mut raw = env::args().skip(1).collect::<Vec<_>>();
    let options = match diagnostics::Options::parse(&mut raw) {
        Ok(opts) => opts,
        Err(err) => return diagnostics::Options::default().print(report::failed(err)),
    };
    let print_report =
        |profile: &str, result: Result<Report>| options.print(finish_report(profile, result));
    let mut args = raw.into_iter();
    let first = args.next().unwrap_or_default();
    if matches!(
        first.as_str(),
        "modules" | "linked" | "flow" | "artifact" | "package"
    ) {
        let cmd = args.next().unwrap_or_default();
        if matches!(cmd.as_str(), "help" | "--help" | "-h") {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        if first == "flow" {
            return print_report(flow::PROFILE, flow::dispatch(&cmd, args.collect()));
        }
        let format = match first.as_str() {
            "artifact" => linked::Format::Artifact,
            "package" => linked::Format::Package,
            "linked" => linked::Format::Linked,
            _ => return print_report(modules::PROFILE, modules::dispatch(&cmd, args.collect())),
        };
        return print_report(
            format.profile(),
            linked::dispatch(format, &cmd, args.collect()),
        );
    }
    let (profile, cmd) = match first.as_str() {
        "values" => (Profile::Values, args.next().unwrap_or_default()),
        "descent" => (Profile::Descent, args.next().unwrap_or_default()),
        _ => (Profile::BigInt, first),
    };
    if matches!(cmd.as_str(), "help" | "--help" | "-h") {
        println!("{HELP}");
        return ExitCode::SUCCESS;
    }
    print_report(profile.name(), dispatch(profile, &cmd, args.collect()))
}

fn finish_report(profile: &str, result: Result<Report>) -> Report {
    result.unwrap_or_else(|e| {
        if profile == flow::PROFILE {
            return flow::failed(e);
        }
        let mut failed = report::failed(e);
        failed.json["profile"] = profile.into();
        failed
    })
}

#[cfg(test)]
mod acceptance;
#[cfg(test)]
mod descent_tests;
#[cfg(test)]
mod value_tests;
