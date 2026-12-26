//! One recursive declaration over a complete arithmetic progression.
//! The transition bound grows with the number of recursive calls.
use crate::{
    Error, Report, Result, Snapshot,
    whole_file::{Module, WholeFile, base_claim, embedded},
};
use serde_json::{Value, json};

pub struct Descent;

fn bigint(v: &Value) -> bool {
    let Some(n) = v.as_str().and_then(|s| s.strip_suffix('n')) else {
        return false;
    };
    let digits = n.strip_prefix('-').unwrap_or(n);
    n == "0"
        || (!digits.is_empty()
            && !digits.starts_with('0')
            && digits.bytes().all(|b| b.is_ascii_digit()))
}

impl WholeFile for Descent {
    const PROFILE: &'static str = "bigint-descent-v1";
    const GOAL: &'static str = "CheckedDescent.module_claims";
    const FILE_GOAL: &'static str = "CheckedDescent.file_result";
    const INSTANCE_GOALS: &'static [&'static str] = &[
        "CheckedDescent.binding",
        "CheckedDescent.reduced",
        Self::GOAL,
        Self::FILE_GOAL,
    ];

    const MODULES: &'static [Module] = embedded!(
        Syntax,
        Contract,
        DescentMachine,
        Descent,
        DescentSource,
        DescentQuadratic,
        DescentCheck,
        DescentContract,
        DescentCertificate,
        DescentProtocol,
    );
    const AUDIT: Module = ("DescentGates", include_str!("../lean/DescentGates.lean"));
    const INSPECT: Module = (
        "DescentInspect",
        include_str!("../lean/DescentInspect.lean"),
    );
    const REPLAY: Module = ("DescentReplay", include_str!("../lean/DescentReplay.lean"));
    const GATES: &'static [&'static str] = &[
        "JsProof.Descent.tick_iff",
        "JsProof.Descent.deterministic",
        "JsProof.Descent.run_done_iff",
        "JsProof.Descent.Steps.unique",
        "JsProof.Descent.Steps.budget",
        "JsProof.Descent.Diverges.no_result",
        "JsProof.Descent.Diverges.exhausted",
        "JsProof.Descent.Scheme.exec_iff",
        "JsProof.Descent.Scheme.exact_steps",
        "JsProof.Descent.Scheme.diverges_iff",
        "JsProof.Descent.Scheme.total_iff",
        "JsProof.Descent.Scheme.certify",
        "JsProof.Descent.Source.parseOne",
        "JsProof.Descent.Source.Corresponds.unique",
        "JsProof.Descent.Source.Corresponds.executes_iff",
        "JsProof.Descent.Source.Corresponds.divergent_iff",
        "JsProof.Descent.Source.Corresponds.satisfies_iff",
        "JsProof.Descent.Quadratic.three_iff",
        "JsProof.Descent.Quadratic.proved_iff",
        "JsProof.Descent.Quadratic.refuted_iff",
        "JsProof.Descent.Quadratic.exposes",
        "JsProof.Descent.Source.Corresponds.proved_iff",
        "JsProof.Descent.Source.Corresponds.refuted_iff",
        "JsProof.Descent.Spec.parseOne",
        "JsProof.Descent.link",
        "JsProof.Descent.Bound.frontend",
        "JsProof.Descent.Bound.unique",
        "JsProof.Descent.measured_exact",
        "JsProof.Descent.certify",
        "JsProof.Descent.disjoint",
        "JsProof.Descent.source_claims",
        "JsProof.Descent.FromSource.file_result",
    ];

    fn validate_tickets(ds: &[Value], ts: &[Value]) -> Result<()> {
        let ([d], [t]) = (ds, ts) else {
            return Err(Error::new("audit", "expected a single recurrence"));
        };
        if d["op"] != "+"
            || !bigint(&d["seed"])
            || !bigint(&d["base"])
            || d["base"] != t["pre"]["base"]
            || !bigint(&d["stride"])
            || d["stride"] != t["pre"]["stride"]
            || d["stride"] == "0n"
            || d["stride"].as_str().is_some_and(|s| s.starts_with('-'))
            || ["square", "linear", "constant", "scale"]
                .iter()
                .any(|&k| !bigint(&t["post"][k]))
            || t["post"]["scale"] == "0n"
        {
            return Err(Error::new("audit", "unexpected recurrence or contract"));
        }
        let proved = t["verdict"] == "proved";
        let depth = t["depth"].as_u64();
        if !matches!(depth, Some(0..=2))
            || (proved && depth != Some(0))
            || (!proved && t["verdict"] != "refuted")
            || t["cost"] != json!({"constant":8,"perCall":18})
            || t["steps"].as_u64() != depth.map(|k| 18 * k + 8)
            || !t["sample"]
                .as_array()
                .is_some_and(|a| a.len() == 1 && bigint(&a[0]))
            || !bigint(&t["actual"]["return"])
            || !bigint(&t["lhs"])
            || !bigint(&t["rhs"])
            || (t["lhs"] == t["rhs"]) != proved
        {
            return Err(Error::new(
                "audit",
                "unexpected recurrence witness or step count",
            ));
        }
        Ok(())
    }

    fn record(
        report: &mut Report,
        input: &Snapshot,
        case: &str,
        checked: &Value,
        _: Option<u32>,
    ) -> bool {
        let d = &checked["declarations"][0];
        let t = &checked["tickets"][0];
        let mut row = base_claim(input, case, d);
        row["theorem"] = json!(Self::GOAL);
        row["evidence"] = json!("lean-full-source");
        row["verdict"] = t["verdict"].clone();
        row["pre"] = t["pre"].clone();
        row["post"] = t["post"].clone();
        row["preWitness"] = t["sample"].clone();
        row["stepBound"] = t["cost"].clone();
        row["checks"] = json!({"nonempty":true,"total":true,"unique":true,
            "terminates":true,"isolated":true,"callsRespect":true});
        if t["verdict"] == "refuted" {
            row["witness"] = json!({"args":t["sample"],"depth":t["depth"],"steps":t["steps"],
                "completion":t["actual"],"lhs":t["lhs"],"rhs":t["rhs"],"minimal":true});
        }
        report.json["inputs"][0]["declarations"] = json!(1);
        report.json["claims"] = json!([row]);
        true
    }
}
