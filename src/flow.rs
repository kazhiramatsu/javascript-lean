//! UserProof is trusted Lean source and can execute arbitrary code as the user.
//! No bundle, source text or generated file selects a proof to execute.
use crate::{
    Error, HELP, Report, Result, Snapshot, argument, inputs,
    lean::{self, Audit, Build},
    number, sha256, single_path,
    whole_file::{Module, embedded},
};
use serde_json::json;
use std::{
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

#[cfg(test)]
#[path = "flow_tests.rs"]
mod tests;

pub const PROFILE: &str = "flow-v1";
const SCHEMA: &str = "js-lean.flow-report/1";
const TRUST: &str = "Flow check executes trusted Lean source with your permissions, without a sandbox. Never supply untrusted code or proof bundles.";

// Only the fixed model is present on the import path during the model audit.
// FlowInput and UserProof are per-job modules in a fresh directory.
const MODEL: &[Module] = embedded!(
    FlowPlan,
    FlowRun,
    NumberValue,
    Syntax,
    TextValue,
    ValueLogic,
    ValueInput,
    ValueDomain,
    ObjectModel,
    FlowSyntax,
    ObjectDescriptor,
    ObjectAccess,
    ObjectRules,
    ObjectToDescriptor,
    ObjectCompound,
    ObjectCompoundOrder,
    ObjectAssignPlan,
    ObjectToPrimitive,
    ObjectToPrimitiveLaws,
    ObjectExoticPrimitive,
    ObjectCompoundBinary,
    NumberPrecision,
    NumberOrder,
    Test262Number,
    Test262DecimalGrid,
    Test262DecimalRound,
    Test262Decimal,
    Test262ObjectBoxNumbers,
    Test262NumberExponent,
    Test262NumericText,
    NumberArithmetic,
    FlowNumber,
    Machine,
    Correspondence,
    FlowPrimitive,
    FlowWorld,
    ObjectKeys,
    ObjectProxyChecks,
    ObjectProxyDispatch,
    ObjectEffects,
    ObjectProxySet,
    ObjectAssignTrace,
    ObjectAssign,
    ObjectAssignOrder,
    ObjectAssignOrdinary,
    ObjectProxyAssign,
    ObjectBounds,
    ObjectPrototypeWalk,
    ObjectPrototype,
    ObjectPrototypeAPI,
    ObjectPrototypeChange,
    Test262DecimalEquiv,
    Test262NumberTextGrid,
    Test262NumberText,
    FlowProperty,
    FlowEvaluate,
    FlowLex,
    FlowExpr,
    FlowScope,
    FlowSource,
    FlowExecute,
    FlowLaws,
    FlowVisit,
    FlowContract,
    ObjectPrototypeAllocation,
    FlowHeap,
    FlowResult,
    FlowMachine,
    FlowProgress,
    FlowRules,
    FlowEffects,
    FlowControl,
    FlowSpecs,
    Test262Reflexivity,
);
const AUDIT: &str = include_str!("../lean/FlowAudit.lean");
const INPUT: &str = include_str!("../lean/FlowInput.lean");
const INIT: &str = include_str!("../lean/FlowInit.lean");
const CHECK: &str = include_str!("../lean/FlowCheck.lean");
const GOAL: &str = "CheckedFlow.module_result";
const GOALS: &[&str] = &["FlowInput.binding", GOAL];

fn model_id() -> String {
    let mut parts = vec![PROFILE.to_owned()];
    for (name, source) in MODEL.iter().copied().chain([
        ("FlowAudit", AUDIT),
        ("FlowInput", INPUT),
        ("FlowInit", INIT),
        ("FlowCheck", CHECK),
        ("toolchain", lean::TOOLCHAIN),
    ]) {
        parts.push(format!("{name}={}", sha256(source)));
    }
    sha256(&parts.join("\n"))
}

fn gates(source: &str) -> Result<Vec<&str>> {
    let mut names = Vec::new();
    for line in source.lines() {
        let Some(name) = line.trim().strip_prefix("#print axioms ") else {
            continue;
        };
        let name = name.trim();
        if !name.contains('.')
            || name.split('.').any(str::is_empty)
            || name.contains(char::is_whitespace)
            || names.contains(&name)
        {
            return Err(Error::new("audit", "invalid FlowAudit theorem inventory"));
        }
        names.push(name);
    }
    if names.is_empty() {
        return Err(Error::new("audit", "missing FlowAudit theorems"));
    }
    Ok(names)
}

struct Request {
    input: Snapshot,
    path: PathBuf,
    trusted_proof: Option<String>,
    timeout: Duration,
}

fn read(path: &Path, limit: u64) -> Result<String> {
    inputs::read_limited(path, limit)
        .map_err(|e| Error::new(&e.code, format!("{}: {}", path.display(), e.message)))
}

fn request(command: &str, mut args: Vec<String>) -> Result<Request> {
    let flag = match command {
        "init" => "--out",
        "check" => "--trusted-proof",
        _ => return Err(Error::new("usage", HELP)),
    };
    let path = argument(&mut args, flag)?
        .map(PathBuf::from)
        .ok_or_else(|| Error::new("usage", format!("flow {command} requires {flag} FILE.lean")))?;
    let timeout =
        Duration::from_millis(number(&mut args, "--timeout-ms", 90000, 1, 300000)? as u64);
    if let Some(i) = args.iter().position(|s| s == "--json") {
        args.remove(i);
    }
    let src = single_path(&args)?;
    let module = src
        .file_name()
        .and_then(|s| s.to_str())
        .filter(|name| inputs::valid_module(name))
        .ok_or_else(|| {
            Error::new(
                "unsupported-extension",
                "expected an ASCII .js or .mjs module",
            )
        })?;
    if path.extension().is_none_or(|s| s != "lean") {
        return Err(Error::new(
            "unsupported-extension",
            format!("{flag} requires a .lean file"),
        ));
    }
    let input = Snapshot {
        module: module.to_owned(),
        source: read(src, inputs::MAX_INPUT)?,
        spec: String::new(),
        paths: None,
    };
    let trusted_proof = if command == "check" {
        Some(read(&path, inputs::MAX_CERT)?)
    } else {
        // Fast diagnostic before building the model. create_new enforces this
        // again when writing, including a file that appeared during the build.
        if path.symlink_metadata().is_ok() {
            return Err(exists(&path));
        }
        None
    };
    Ok(Request {
        input,
        path,
        trusted_proof,
        timeout,
    })
}

fn exists(path: &Path) -> Error {
    Error::new(
        "output-exists",
        format!("refusing to overwrite {}", path.display()),
    )
}

fn write_template(path: &Path, text: &str) -> Result<()> {
    if text.trim().is_empty() {
        return Err(Error::new("audit", "FlowInit produced an empty template"));
    }
    let mut output = File::create_new(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists {
            exists(path)
        } else {
            Error::new("io-error", format!("{}: {e}", path.display()))
        }
    })?;
    output.write_all(text.as_bytes())?;
    Ok(())
}

fn compile(build: &Build, cwd: &Path, name: &str, text: &str) -> Result<()> {
    let file = format!("./{name}.lean");
    fs::write(cwd.join(&file), text)?;
    let output = build.lean(cwd, name, &["-o", &format!("{name}.olean"), &file])?;
    if !output.is_empty() {
        return Err(Error::new(
            "audit",
            format!("unexpected output from {name}.lean"),
        ));
    }
    Ok(())
}

fn check(build: &Build, cwd: &Path, proof: &str) -> Result<Audit> {
    compile(build, cwd, "UserProof", proof)?;
    fs::write(cwd.join("FlowCheck.lean"), CHECK)?;
    let output = build.lean(cwd, "FlowCheck", &["./FlowCheck.lean"])?;
    lean::audit(&output, GOALS)
}

pub fn dispatch(command: &str, args: Vec<String>) -> Result<Report> {
    let start = Instant::now();
    let Request {
        input,
        path,
        trusted_proof,
        timeout,
    } = request(command, args)?;
    let build = Build::for_modules(timeout, MODEL, AUDIT, &gates(AUDIT)?)?;
    let input_start = Instant::now();
    let job = build.job(&input)?;
    let cwd = job.path();
    compile(&build, cwd, "FlowInput", INPUT)
        .map_err(|e| Error::new(&e.code, format!("{}: {}", input.module, e.message)))?;
    let input_ms = input_start.elapsed().as_millis();
    let action = Instant::now();
    let (status, proof, audit, goal) = if let Some(proof) = trusted_proof {
        let audit = check(&build, cwd, &proof)
            .map_err(|e| Error::new(&e.code, format!("{}: {}", path.display(), e.message)))?;
        ("proved", proof, audit, Some(GOAL))
    } else {
        fs::write(cwd.join("FlowInit.lean"), INIT)?;
        let text = build.lean(cwd, "FlowInit", &["--run", "./FlowInit.lean"])?;
        write_template(&path, &text)?;
        ("initialized", text, Audit::new(), None)
    };
    let elapsed = action.elapsed().as_millis();
    let checked = goal.is_some();
    let data = json!({
        "schema":SCHEMA, "profile":PROFILE, "mode":"strict-module", "command":command,
        "ok":true, "status":status, "goal":goal, "trust":TRUST, "sandboxed":false,
        "executedTrustedProof":checked,
        "module":input.module, "sourceBytes":input.source.len(), "sourceSha256":sha256(&input.source),
        "proofFile":path, "proofBytes":proof.len(), "proofSha256":sha256(&proof),
        "modelSha256":model_id(), "modelAudit":build.gates, "proofAudit":audit,
        "run":{
            "threads":1, "lean":build.version, "toolchain":lean::TOOLCHAIN.trim(),
            "timeoutMs":timeout.as_millis(), "leanMemoryLimitMiB":1024,
            "coldMs":build.cold_ms, "inputMs":input_ms,
            "proofMs":checked.then_some(elapsed), "initMs":(!checked).then_some(elapsed),
            "elapsedMs":start.elapsed().as_millis(),
        },
    });
    Ok(Report {
        json: data,
        code: 0,
    })
}

pub fn failed(error: Error) -> Report {
    Report {
        code: 2,
        json: json!({
            "schema":SCHEMA, "profile":PROFILE, "mode":"strict-module",
            "ok":false, "status":"unknown", "goal":null, "errors":[error],
            "trust":TRUST, "sandboxed":false, "run":{"threads":1},
            "proofAudit":{}, "modelAudit":{},
        }),
    }
}
