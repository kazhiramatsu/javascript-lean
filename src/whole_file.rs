//! The whole-file analyzers propose and independently reconstruct the
//! complete inventory. A diagnostic-only path cannot produce a claim.
use crate::{
    Error, Report, Result, Snapshot,
    inputs::{self, Identity},
    lean::{self, Audit, Build},
    sha256,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    fs,
    path::Path,
    time::{Duration, Instant},
};

pub type Module = (&'static str, &'static str);

macro_rules! embedded {
    ($($module:ident),+ $(,)?) => {
        &[$((stringify!($module), include_str!(concat!("../lean/", stringify!($module), ".lean")))),+]
    };
}

pub(crate) use embedded;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Echo {
    file: String,
    source: String,
    spec: String,
    result: Value,
}

fn declarations(result: &Value) -> Result<&[Value]> {
    let ds = result["declarations"]
        .as_array()
        .ok_or_else(|| Error::new("audit", "missing declaration inventory"))?;
    let mut last = None;
    let mut names = std::collections::BTreeSet::new();
    for d in ds {
        let pos = d["offset"].as_u64();
        if pos <= last
            || d["name"]
                .as_str()
                .is_none_or(|s| s.is_empty() || !names.insert(s))
            || !d["param"].is_string()
            || !d["exported"].is_boolean()
        {
            return Err(Error::new("audit", "invalid declaration inventory"));
        }
        last = pos;
    }
    Ok(ds)
}

// Unknowns from a parse error carry no theorem. In particular a missing
// inventory is reported as unclassified, never as an empty passing file.
pub fn base_claim(input: &Snapshot, case: &str, d: &Value) -> Value {
    let mut claim = d.clone();
    claim["caseId"] = json!(case);
    claim["functionId"] = json!(format!(
        "{}:{}@{}",
        input.module,
        d["name"].as_str().unwrap(),
        d["offset"]
    ));
    claim
}

fn failed(
    mut report: Report,
    input: &Snapshot,
    case: &str,
    ds: &[Value],
    error: &Value,
    start: Instant,
) -> Report {
    report.error(error);
    report.json["claims"] = Value::Array(
        ds.iter()
            .map(|d| {
                let mut claim = base_claim(input, case, d);
                claim["verdict"] = json!("unknown");
                claim["reason"] = error.clone();
                claim
            })
            .collect(),
    );
    report.finish(start)
}

pub trait WholeFile {
    const PROFILE: &'static str;
    const GOAL: &'static str;
    const FILE_GOAL: &'static str;
    const INSTANCE_GOALS: &'static [&'static str];
    const MODULES: &'static [Module];
    const AUDIT: Module;
    const REPLAY: Module;
    const INSPECT: Module;
    const GATES: &'static [&'static str];

    fn validate_tickets(ds: &[Value], ts: &[Value]) -> Result<()>;

    fn record(
        report: &mut Report,
        input: &Snapshot,
        case: &str,
        checked: &Value,
        budget: Option<u32>,
    ) -> bool;

    fn identity() -> Identity {
        let parts = Self::MODULES
            .iter()
            .copied()
            .chain([
                Self::AUDIT,
                Self::REPLAY,
                Self::INSPECT,
                ("toolchain", lean::TOOLCHAIN),
            ])
            .map(|(name, contents)| format!("{name}={}", sha256(contents)))
            .collect::<Vec<_>>();
        Identity {
            profile: Self::PROFILE,
            model: sha256(&parts.join("\n")),
            goal: Self::GOAL,
        }
    }

    fn build(timeout: Duration) -> Result<Build> {
        Build::for_modules(timeout, Self::MODULES, Self::AUDIT.1, Self::GATES)
    }

    fn check(build: &Build, input: &Snapshot) -> Result<(Value, Audit)> {
        let job = build.job(input)?;
        let cwd = job.path();
        let (name, text) = Self::REPLAY;
        let path = format!("./{name}.lean");
        fs::write(cwd.join(&path), text)?;
        let out = build.lean(cwd, name, &[&path])?;
        let (lines, data) = out
            .split_once("\ndata ")
            .ok_or_else(|| Error::new("audit", "missing checked data"))?;
        let mut gates = build.gates.clone();
        gates.extend(lean::audit(lines, Self::INSTANCE_GOALS)?);
        let echo: Echo = serde_json::from_str(data)?;
        if echo.file != input.module || echo.source != input.source || echo.spec != input.spec {
            return Err(Error::new(
                "input-mismatch",
                "Lean read different input bytes",
            ));
        }
        Self::validate(&echo.result)?;
        Ok((echo.result, gates))
    }

    fn validate(result: &Value) -> Result<()> {
        let ds = declarations(result)?;
        let ts = result["tickets"]
            .as_array()
            .ok_or_else(|| Error::new("audit", "missing verdict inventory"))?;
        if ds.is_empty()
            || ds.len() != ts.len()
            || result.get("error").is_some()
            || result["allProved"] != ts.iter().all(|t| t["verdict"] == "proved")
            || result["anyRefuted"] != ts.iter().any(|t| t["verdict"] == "refuted")
        {
            return Err(Error::new("audit", "incomplete file verdict"));
        }

        if ds.iter().zip(ts).any(|(d, t)| {
            ["name", "param", "offset", "exported"]
                .iter()
                .any(|&k| d[k] != t[k])
        }) {
            return Err(Error::new("audit", "ticket and declaration disagree"));
        }
        Self::validate_tickets(ds, ts)
    }

    fn verify(
        build: &Build,
        input: &Snapshot,
        case: &str,
        budget: Option<u32>,
        dir: Option<&Path>,
    ) -> Result<Report> {
        let start = Instant::now();
        let mut report = Report::new_for(build, input, "verify", case, Self::identity());
        report.json["resources"]["budget"] = json!(budget);
        let job = build.job(input)?;
        let (name, text) = Self::INSPECT;
        let path = format!("./{name}.lean");
        fs::write(job.path().join(&path), text)?;
        let raw = build.lean(job.path(), name, &["--run", &path])?;
        let proposed: Value = serde_json::from_str(&raw)?;
        report.json["resources"]["searchMs"] = json!(start.elapsed().as_millis());
        let ds = declarations(&proposed)?;
        report.json["inputs"][0]["declarations"] = json!((!ds.is_empty()).then_some(ds.len()));
        if let Some(error) = proposed.get("error") {
            return Ok(failed(report, input, case, ds, error, start));
        }
        let kernel = Instant::now();
        let verdict = Self::check(build, input);
        report.json["resources"]["checkMs"] = json!(kernel.elapsed().as_millis());
        let (checked, gates) = match verdict {
            Ok(v) => v,
            Err(e) => return Ok(failed(report, input, case, ds, &json!(e), start)),
        };
        if checked != proposed {
            return Err(Error::new(
                "audit",
                "diagnostic and kernel results disagree",
            ));
        }
        report.set_audit(&gates, Self::GOAL, Self::FILE_GOAL);
        if Self::record(&mut report, input, case, &checked, budget)
            && let Some(dir) = dir
        {
            let tickets = checked["tickets"].as_array().unwrap();
            report.json["certificateSha256"] =
                json!(inputs::save_with(dir, input, tickets, Self::identity())?);
        }
        Ok(report.finish(start))
    }

    fn replay(
        build: &Build,
        input: &Snapshot,
        case: &str,
        tickets: &[Value],
        digest: &str,
    ) -> Result<Report> {
        let start = Instant::now();
        let mut report = Report::new_for(build, input, "replay", case, Self::identity());
        let (checked, gates) = Self::check(build, input)?;
        if checked["tickets"].as_array().map(Vec::as_slice) != Some(tickets) {
            return Err(Error::new(
                "invalid-proof",
                "stored tickets differ from kernel reconstruction",
            ));
        }
        report.json["resources"]["checkMs"] = json!(start.elapsed().as_millis());
        report.json["certificateSha256"] = json!(digest);
        report.set_audit(&gates, Self::GOAL, Self::FILE_GOAL);
        Self::record(&mut report, input, case, &checked, None);
        Ok(report.finish(start))
    }
}
