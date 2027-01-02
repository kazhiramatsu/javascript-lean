use crate::{
    Error, PROFILE, Result, Snapshot,
    inputs::{self, Identity},
    lean::{self, Audit, Build},
};
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::Path, time::Instant};

pub struct Report {
    pub json: Value,
    pub code: u8,
}

impl Report {
    pub fn same_evidence(&self, other: &Self) -> bool {
        self.code == other.code
            && self.code < 2
            && [
                "inputs",
                "claims",
                "proofAudit",
                "certificateSha256",
                "summary",
            ]
            .iter()
            .all(|key| self.json[key] == other.json[key])
    }

    pub fn new(build: &Build, input: &Snapshot, mode: &str, case: &str) -> Self {
        Self::new_for(build, input, mode, case, Identity::m1())
    }

    pub(crate) fn new_for(
        build: &Build,
        input: &Snapshot,
        mode: &str,
        case: &str,
        id: Identity,
    ) -> Self {
        Self {
            code: 2,
            json: json!({
                "schema": "js-lean.report/1", "profile": id.profile, "mode": mode, "ok": false,
                "run": {
                    "toolchain": lean::TOOLCHAIN.trim(), "lean":build.version,
                    "commit": option_env!("GITHUB_SHA"), "driver": env!("CARGO_PKG_VERSION"),
                    "model":id.model, "os": std::env::consts::OS, "cpu":std::env::consts::ARCH,
                    "threads":1, "caseId":case, "seed":null,
                },
                "inputs":[input.summary()], "claims":[], "observations":[], "errors":[],
                "proofAudit":{}, "resources":{
                    "coldMs": build.cold_ms, "timeoutMs":build.timeout.as_millis(),
                    "leanMemoryLimitMiB":1024, "peakBytes":null,
                },
            }),
        }
    }

    fn add_audit(&mut self, gates: &Audit) {
        let goal = if gates.contains_key(lean::GOAL) {
            lean::GOAL
        } else {
            lean::ONE
        };
        self.set_audit(gates, goal, lean::FILE_GOAL);
    }

    pub(crate) fn set_audit(&mut self, gates: &Audit, goal: &str, file: &str) {
        let axioms = gates.values().flatten().collect::<BTreeSet<_>>();
        self.json["proofAudit"] = json!({
            "goal": goal, "theorems":gates.keys().collect::<Vec<_>>(),
            "dependencies":gates, "axioms":axioms, "kernel":true,
            "fileTheorem":gates.contains_key(file).then_some(file),
        });
    }

    fn record(&mut self, decl: &Value, checked: Option<(&Value, &Value)>, reason: Option<&Value>) {
        let module = self.json["inputs"][0]["module"].as_str().unwrap();
        let name = decl["name"].as_str().unwrap();
        let mut claim = decl.clone();
        claim["caseId"] = self.json["run"]["caseId"].clone();
        claim["functionId"] = json!(format!("{module}:{name}@{}", decl["offset"]));
        if let Some((t, expected)) = checked {
            claim["theorem"] = self.json["proofAudit"]["goal"].clone();
            claim["evidence"] = json!("lean-full-source");
            claim["verdict"] = t["verdict"].clone();
            claim["stepBound"] = t["bound"].clone();
            claim["preWitness"] = t["sample"].clone();
            claim["checks"] = json!({
                "nonempty":true, "total":true, "unique":true, "terminates":true,
                "callsRespect":true, "isolated":true,
            });
            if t["verdict"] == "refuted" {
                claim["witness"] = json!({"args": t["sample"], "completion": t["actual"]});
                if let Some(wanted) = expected.get(name) {
                    claim["expected"] = wanted.clone();
                }
            }
        } else {
            claim["verdict"] = json!("unknown");
            claim["reason"] = reason
                .cloned()
                .unwrap_or_else(|| json!({"code":"module-unchecked"}));
        }
        self.json["claims"].as_array_mut().unwrap().push(claim);
    }

    pub(crate) fn finish(mut self, start: Instant) -> Self {
        let claims = self.json["claims"].as_array().unwrap();
        let count = |verdict: &str| claims.iter().filter(|c| c["verdict"] == verdict).count();
        let (p, r, u) = (count("proved"), count("refuted"), count("unknown"));
        let declared = &self.json["inputs"][0]["declarations"];
        let missing = declared.as_u64().is_none_or(|d| d as usize != p + r + u);
        let errors = !self.json["errors"].as_array().unwrap().is_empty();
        self.code = if errors || u > 0 || missing || p + r == 0 {
            2
        } else if r > 0 {
            1
        } else {
            0
        };
        self.json["summary"] = json!({"declarations":declared,"proved":p,"refuted":r,"unknown":u,
            "unclassifiedFiles":usize::from(declared.is_null())});
        self.json["status"] = json!(["proved", "refuted", "unknown"][self.code as usize]);
        self.json["ok"] = json!(self.code == 0);
        self.json["resources"]["elapsedMs"] = json!(start.elapsed().as_millis());
        self
    }

    pub(crate) fn error(&mut self, e: &Value) {
        self.json["errors"].as_array_mut().unwrap().push(e.clone());
    }
}

pub fn failed(e: Error) -> Report {
    Report {
        code: 2,
        json: json!({"schema":"js-lean.report/1","profile":PROFILE,"ok":false,
            "status":"unknown","claims":[],"errors":[e],"inputs":[],"observations":[],
            "resources":{},"run":{"threads":1},"proofAudit":{}}),
    }
}

pub fn verify(
    build: &Build,
    input: &Snapshot,
    case: &str,
    budget: u32,
    dir: Option<&Path>,
) -> Result<Report> {
    let start = Instant::now();
    let mut report = Report::new(build, input, "verify", case);
    report.json["resources"]["budget"] = json!(budget);
    let inspection = build.inspect(input, budget)?;
    report.json["resources"]["searchMs"] = json!(start.elapsed().as_millis());
    let decls = inspection["declarations"].as_array();
    report.json["inputs"][0]["declarations"] = json!(decls.map(Vec::len));
    if let Some(error) = inspection.get("error") {
        report.error(error);
        for d in decls.into_iter().flatten() {
            report.record(d, None, Some(error));
        }
        return Ok(report.finish(start));
    }
    let proposals = inspection["proposals"]
        .as_array()
        .ok_or_else(|| Error::new("audit", "missing proposals"))?;
    let decls = decls
        .filter(|ds| !ds.is_empty() && ds.len() == proposals.len())
        .ok_or_else(|| Error::new("audit", "incomplete declaration list"))?;
    let tickets = proposals
        .iter()
        .filter_map(|v| v.get("ticket").cloned())
        .collect::<Vec<_>>();
    let kernel = Instant::now();
    let mut individual = tickets.len() != decls.len();
    if !individual {
        match build.check(input, &tickets, None) {
            Ok((checked, gates, expected)) => {
                if &checked != decls {
                    return Err(Error::new(
                        "audit",
                        "checker inventory disagrees with search",
                    ));
                }
                report.add_audit(&gates);
                for (d, t) in checked.iter().zip(&tickets) {
                    report.record(d, Some((t, &expected)), None);
                }
                if let Some(dir) = dir {
                    report.json["certificateSha256"] = json!(inputs::save(dir, input, &tickets)?);
                }
            }
            Err(e) if e.code == "proof-unchecked" && decls.len() > 1 => {
                individual = true;
                report.error(&json!(e));
            }
            Err(e) => {
                let reason = json!(e);
                report.error(&reason);
                for d in decls {
                    report.record(d, None, Some(&reason));
                }
            }
        }
    }
    if individual {
        // A missing proof must not cause an unrelated refutation to disappear.
        // These goals attest one declaration at a time, never the entire file.
        for (index, (d, proposal)) in decls.iter().zip(proposals).enumerate() {
            if let Some(ticket) = proposal.get("ticket") {
                match build.check(input, std::slice::from_ref(ticket), Some(index)) {
                    Ok((checked, gates, expected)) if &checked == decls => {
                        report.add_audit(&gates);
                        report.record(d, Some((ticket, &expected)), None);
                    }
                    Ok(_) => return Err(Error::new("audit", "inconsistent individual inventory")),
                    Err(e) => {
                        let reason = json!(e);
                        report.error(&reason);
                        report.record(d, None, Some(&reason));
                    }
                }
            } else {
                let error = proposal
                    .get("error")
                    .ok_or_else(|| Error::new("audit", "empty proposal"))?;
                report.error(error);
                report.record(d, None, Some(error));
            }
        }
    }
    report.json["resources"]["checkMs"] = json!(kernel.elapsed().as_millis());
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
    let mut report = Report::new(build, input, "replay", case);
    let (checked, gates, expected) = build.check(input, tickets, None)?;
    report.json["resources"]["checkMs"] = json!(start.elapsed().as_millis());
    report.json["certificateSha256"] = json!(digest);
    report.json["inputs"][0]["declarations"] = json!(checked.len());
    report.add_audit(&gates);
    for (d, t) in checked.iter().zip(tickets) {
        report.record(d, Some((t, &expected)), None);
    }
    Ok(report.finish(start))
}
