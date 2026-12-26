//! Primitive expressions have a least uniform fuel for each declaration.
use crate::{
    Error, Report, Result, Snapshot,
    whole_file::{Module, WholeFile, base_claim, embedded},
};
use serde_json::{Value, json};

pub struct Values;

impl WholeFile for Values {
    const PROFILE: &'static str = "pure-values-v2";
    const GOAL: &'static str = "CheckedValues.module_claims";
    const FILE_GOAL: &'static str = "CheckedValues.file_result";
    const INSTANCE_GOALS: &'static [&'static str] = &[
        "CheckedValues.binding",
        "CheckedValues.reduced",
        Self::GOAL,
        Self::FILE_GOAL,
        "CheckedValues.minimum",
    ];

    const MODULES: &'static [Module] = embedded!(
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
    const AUDIT: Module = ("ValueGates", include_str!("../lean/ValueGates.lean"));
    const REPLAY: Module = ("ValueReplay", include_str!("../lean/ValueReplay.lean"));
    const INSPECT: Module = ("ValueInspect", include_str!("../lean/ValueInspect.lean"));
    const GATES: &'static [&'static str] = &[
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

    fn validate_tickets(ds: &[Value], ts: &[Value]) -> Result<()> {
        for (d, t) in ds.iter().zip(ts) {
            let Some(budget) = t["budget"].as_u64() else {
                return Err(Error::new("audit", "missing least budget"));
            };
            if d["bound"] != t["bound"]
                || !matches!(d["bound"].as_u64(), Some(1..))
                || Some(budget) > d["bound"].as_u64()
            {
                return Err(Error::new("audit", "ticket and declaration disagree"));
            }
            let reason = t.get("reason");
            let sample = t.get("sample");
            let actual = t.get("actual");
            let expected = t.get("expected");
            let populated =
                budget > 0 && t["sample"].as_array().is_some_and(|args| args.len() == 1);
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
                row["reason"] =
                    json!({"code":"budget-exhausted","required":steps,"available":limit});
                claims.push(row);
                continue;
            }
            row["theorem"] = json!(Self::GOAL);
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
}
