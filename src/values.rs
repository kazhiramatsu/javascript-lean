//! Full-source checker for primitive values. The diagnostic pass can only
//! propose a candidate. The kernel rechecks the source, contracts, program,
//! verdicts and exact costs before any evidence enters the report.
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

pub const PROFILE: &str = "pure-values-v2";
const GOAL: &str = "CheckedValues.module_claims";
const FILE_GOAL: &str = "CheckedValues.file_result";
const INSTANCE_GOALS: &[&str] = &[
    "CheckedValues.binding",
    "CheckedValues.reduced",
    GOAL,
    FILE_GOAL,
    "CheckedValues.minimum",
];

macro_rules! embedded {
    ($($module:ident),+ $(,)?) => {
        &[$((stringify!($module), include_str!(concat!("../lean/", stringify!($module), ".lean")))),+]
    };
}

const MODULES: &[(&str, &str)] = embedded!(
    Syntax,
    Source,
    Contract,
    Frontend,
    NumberValue,
    NumberPrecision,
    NumberOrder,
    TextValue,
    ValueLogic,
    ValueInput,
    ValueMachine,
    ValueDomain,
    ValueSource,
    ValueModel,
    SourceFacts,
    ValueSpec,
    ValueContract,
    ValueFrontend,
    ValueEquivalence,
    ValueDecision,
    ValueComplete,
    ValueClassification,
    ValueCost,
    ValueCostExact,
    ValueBudget,
    ValueBudgetClaim,
    ValueCertificate,
    ValueFileClassification,
    ValueProgramBudget,
    ValueTicketBudget,
    ValueProtocol,
);
const AUDIT: &str = include_str!("../lean/ValueGates.lean");
const REPLAY: &str = include_str!("../lean/ValueReplay.lean");
const INSPECT: &str = include_str!("../lean/ValueInspect.lean");
const GATES: &[&str] = &[
    "JsProof.Values.Source.parseAll_sound",
    "JsProof.Values.Source.parseAll_supported",
    "JsProof.Values.Source.parseAll_exec",
    "JsProof.Values.Source.parseAll_of_stages",
    "JsProof.Values.tick_iff",
    "JsProof.Values.deterministic",
    "JsProof.Values.exec_iff",
    "JsProof.Values.terminates",
    "JsProof.Values.covers",
    "JsProof.Values.eval_exact",
    "JsProof.Values.exec_exact",
    "JsProof.Values.normalize_universal",
    "JsProof.Values.Expect.exact",
    "JsProof.Values.valid_iff",
    "JsProof.Values.uniform",
    "JsProof.Values.analyze_sound",
    "JsProof.Values.analyze_resolved",
    "JsProof.Values.analyze_proved_iff",
    "JsProof.Values.analyze_refuted_iff",
    "JsProof.Values.analyze_blocked_iff",
    "JsProof.Values.analyze_empty_iff",
    "JsProof.Values.binding",
    "JsProof.Values.Bound.supported",
    "JsProof.Values.Inventory.count",
    "JsProof.Values.Inventory.functions",
    "JsProof.Values.Inventory.tickets",
    "JsProof.Values.source_claims",
    "JsProof.Values.file_result",
    "JsProof.Values.Function.budget_iff",
    "JsProof.Values.Function.budget_exhausted_iff",
    "JsProof.Values.Bound.budget_valid_iff",
    "JsProof.Values.FromSource.budget",
    "JsProof.Values.FromSource.classified",
    "JsProof.Values.FromSource.all_proved_iff",
    "JsProof.Values.FromSource.counterexample_iff",
    "JsProof.Values.FromSource.lookup_iff",
    "JsProof.Values.FromSource.any_empty_iff",
    "JsProof.Values.FromSource.invalid_iff",
    "JsProof.Values.Checks.ticket_le_bound",
    "JsProof.Values.Checks.budget_iff",
    "JsProof.Values.Checks.budget_exhausted_iff",
    "JsProof.Values.Checks.budget_claim",
    "JsProof.Values.Inventory.maximum",
    "JsProof.Values.FromSource.maximum",
    "JsProof.Values.Ticket.fields",
    "JsProof.Values.resultFields",
];

pub fn identity() -> Identity {
    let parts = MODULES
        .iter()
        .copied()
        .chain([
            ("ValueGates", AUDIT),
            ("ValueReplay", REPLAY),
            ("ValueInspect", INSPECT),
            ("toolchain", lean::TOOLCHAIN),
        ])
        .map(|(name, contents)| format!("{name}={}", sha256(contents)))
        .collect::<Vec<_>>();
    Identity {
        profile: PROFILE,
        model: sha256(&parts.join("\n")),
        goal: GOAL,
    }
}

pub fn build(timeout: Duration) -> Result<Build> {
    Build::for_modules(timeout, MODULES, AUDIT, GATES)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Echo {
    file: String,
    source: String,
    spec: String,
    result: Value,
}

fn check(build: &Build, input: &Snapshot) -> Result<(Value, Audit)> {
    let job = build.job(input)?;
    let cwd = job.path();
    fs::write(cwd.join("ValueReplay.lean"), REPLAY)?;
    let out = build.lean(cwd, "ValueReplay", &["./ValueReplay.lean"])?;
    let (lines, data) = out
        .split_once("\ndata ")
        .ok_or_else(|| Error::new("audit", "missing checked data"))?;
    let mut gates = build.gates.clone();
    gates.extend(lean::audit(lines, INSTANCE_GOALS)?);
    let echo: Echo = serde_json::from_str(data)?;
    if echo.file != input.module || echo.source != input.source || echo.spec != input.spec {
        return Err(Error::new(
            "input-mismatch",
            "Lean read different input bytes",
        ));
    }
    validate(&echo.result)?;
    Ok((echo.result, gates))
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
            || !matches!(d["bound"].as_u64(), Some(1..))
        {
            return Err(Error::new("audit", "invalid declaration inventory"));
        }
        last = pos;
    }
    Ok(ds)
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
    for (d, t) in ds.iter().zip(ts) {
        let Some(budget) = t["budget"].as_u64() else {
            return Err(Error::new("audit", "missing least budget"));
        };
        if ["name", "param", "exported", "offset", "bound"]
            .iter()
            .any(|&k| t[k] != d[k])
            || Some(budget) > d["bound"].as_u64()
        {
            return Err(Error::new("audit", "ticket and declaration disagree"));
        }
        let reason = t.get("reason");
        let sample = t.get("sample");
        let actual = t.get("actual");
        let expected = t.get("expected");
        let populated = budget > 0 && t["sample"].as_array().is_some_and(|args| args.len() == 1);
        let absent = actual.is_none() && expected.is_none();
        let observed = matches!((actual, expected), (Some(a), Some(e)) if a.is_object() && e.is_object() && a != e);
        let ok = match t["verdict"].as_str() {
            Some("proved") => reason.is_none() && populated && absent,
            Some("refuted") => {
                reason.is_none() && populated && observed && t["actual"].get("lookup").is_none()
            }
            Some("unknown") if t["reason"] == "empty-domain" => {
                sample.is_none() && absent && budget == 0
            }
            Some("unknown") if t["reason"] == "prototype-lookup" => {
                populated && observed && t["actual"]["lookup"].is_string()
            }
            _ => false,
        };
        if !ok {
            return Err(Error::new(
                "audit",
                "unexpected verdict or incomplete evidence",
            ));
        }
    }
    Ok(())
}

// Unknowns from a parse error carry no theorem. In particular a missing
// inventory is reported as unclassified, never as an empty passing file.
fn base_claim(input: &Snapshot, case: &str, d: &Value) -> Value {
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

fn record(
    report: &mut Report,
    input: &Snapshot,
    case: &str,
    checked: &Value,
    budget: Option<u32>,
) -> bool {
    let ds = checked["declarations"].as_array().unwrap();
    let tickets = checked["tickets"].as_array().unwrap();
    let mut needed = 0;
    let mut complete = true;
    let mut claims = Vec::with_capacity(ds.len());
    for (d, t) in ds.iter().zip(tickets) {
        let mut row = base_claim(input, case, d);
        let steps = t["budget"].as_u64().unwrap();
        needed = needed.max(steps);
        row["stepBound"] = json!(steps);
        if let Some(limit) = budget
            && steps > u64::from(limit)
        {
            complete = false;
            row["verdict"] = json!("unknown");
            row["reason"] = json!({"code":"budget-exhausted","required":steps,"available":limit});
            claims.push(row);
            continue;
        }
        row["theorem"] = json!(GOAL);
        row["evidence"] = json!("lean-full-source");
        row["verdict"] = t["verdict"].clone();
        if let Some(reason) = t.get("reason") {
            row["reason"] = json!({"code":reason});
        }
        if let Some(args) = t.get("sample") {
            row["preWitness"] = args.clone();
        }
        if t.get("actual").is_some() {
            row["witness"] =
                json!({"args":t["sample"],"completion":t["actual"],"expected":t["expected"]});
        }
        if t["verdict"] != "unknown" {
            row["checks"] = json!({"nonempty":true,"total":true,"unique":true,
                "terminates":true,"isolated":true});
        }
        claims.push(row);
    }
    report.json["resources"]["minimumSteps"] = json!(needed);
    report.json["inputs"][0]["declarations"] = json!(ds.len());
    report.json["claims"] = Value::Array(claims);
    complete
}

pub fn verify(
    build: &Build,
    input: &Snapshot,
    case: &str,
    budget: Option<u32>,
    dir: Option<&Path>,
) -> Result<Report> {
    let start = Instant::now();
    let mut report = Report::new_for(build, input, "verify", case, identity());
    report.json["resources"]["budget"] = json!(budget);
    let job = build.job(input)?;
    fs::write(job.path().join("ValueInspect.lean"), INSPECT)?;
    let raw = build.lean(
        job.path(),
        "ValueInspect",
        &["--run", "./ValueInspect.lean"],
    )?;
    let proposed: Value = serde_json::from_str(&raw)?;
    report.json["resources"]["searchMs"] = json!(start.elapsed().as_millis());
    let ds = declarations(&proposed)?;
    report.json["inputs"][0]["declarations"] = json!((!ds.is_empty()).then_some(ds.len()));
    if let Some(error) = proposed.get("error") {
        return Ok(failed(report, input, case, ds, error, start));
    }
    let kernel = Instant::now();
    let verdict = check(build, input);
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
    report.set_audit(&gates, GOAL, FILE_GOAL);
    if record(&mut report, input, case, &checked, budget)
        && let Some(dir) = dir
    {
        let tickets = checked["tickets"].as_array().unwrap();
        report.json["certificateSha256"] =
            json!(inputs::save_with(dir, input, tickets, identity())?);
    }
    Ok(report.finish(start))
}

pub fn replay(
    build: &Build,
    input: &Snapshot,
    case: &str,
    tickets: &[Value],
    digest: &str,
) -> Result<Report> {
    let start = Instant::now();
    let mut report = Report::new_for(build, input, "replay", case, identity());
    let (checked, gates) = check(build, input)?;
    if checked["tickets"].as_array().map(Vec::as_slice) != Some(tickets) {
        return Err(Error::new(
            "invalid-proof",
            "stored tickets differ from kernel reconstruction",
        ));
    }
    report.json["resources"]["checkMs"] = json!(start.elapsed().as_millis());
    report.json["certificateSha256"] = json!(digest);
    report.set_audit(&gates, GOAL, FILE_GOAL);
    record(&mut report, input, case, &checked, None);
    Ok(report.finish(start))
}
