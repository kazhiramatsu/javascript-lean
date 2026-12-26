//! Test-only expectation reader. Neither the search nor the kernel checker
//! has access to this manifest or the case files.
use crate::{Error, Profile, Report, Result, Snapshot, inputs, sha256};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    time::Duration,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema: String,
    id: String,
    cases: Vec<Entry>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    path: PathBuf,
    declarations: Vec<Declaration>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Declaration {
    name: String,
    offset: u64,
    exported: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    schema: String,
    id: String,
    profile: String,
    source: PathBuf,
    contract: PathBuf,
    expect: Vec<Expectation>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Expectation {
    name: String,
    verdict: String,
    witness: Option<Value>,
}

#[derive(Serialize, Default)]
#[serde(rename_all = "camelCase")]
struct Counts {
    declared: usize,
    proved: usize,
    refuted: usize,
    unknown: usize,
    missing: usize,
    duplicates: usize,
    unexpected: usize,
    expected_positive: usize,
    positive_matches: usize,
    expected_refutation: usize,
    refutation_matches: usize,
    false_accepts: usize,
    replayed: usize,
    files_proved: usize,
    files_unclassified: usize,
}

impl Counts {
    fn compare(&mut self, entry: &Entry, case: &Case, result: &Value, replayed: bool) -> bool {
        let mut found = BTreeMap::new();
        let mut ok = replayed;
        for row in result["claims"].as_array().unwrap() {
            let id = row["name"].as_str().unwrap();
            if found.insert(id, row).is_some() {
                self.duplicates += 1;
                ok = false;
            }
        }
        self.declared += case.expect.len();
        self.files_proved += usize::from(result["status"] == "proved");
        self.files_unclassified += usize::from(result["summary"]["declarations"].is_null());
        for (item, decl) in case.expect.iter().zip(&entry.declarations) {
            let positive = item.verdict == "proved";
            self.expected_positive += usize::from(positive);
            self.expected_refutation += usize::from(!positive);
            let Some(row) = found.remove(item.name.as_str()) else {
                self.missing += 1;
                ok = false;
                continue;
            };
            let module = case
                .source
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            let id = format!("{module}:{}@{}", decl.name, decl.offset);
            if row["functionId"] != id
                || row["offset"] != decl.offset
                || row["exported"] != decl.exported
            {
                self.missing += 1;
                self.unexpected += 1;
                ok = false;
                continue;
            }
            let matches = row["verdict"] == item.verdict
                && row.get("witness") == item.witness.as_ref()
                && row["evidence"] == "lean-full-source"
                && row["caseId"] == case.id;
            match row["verdict"].as_str() {
                Some("proved") => {
                    self.proved += 1;
                    self.positive_matches += usize::from(matches);
                    self.false_accepts += usize::from(!positive);
                }
                Some("refuted") => {
                    self.refuted += 1;
                    self.refutation_matches += usize::from(matches && replayed);
                }
                _ => self.unknown += 1,
            }
            self.replayed += usize::from(replayed);
            ok &= matches;
        }
        self.unexpected += found.len();
        ok && found.is_empty()
    }
}

fn validate(profile: Profile, case: &Case, entry: &Entry) -> Result<()> {
    let mut names = BTreeSet::new();
    if case.schema != "js-lean.case/1"
        || case.id.is_empty()
        || case.profile != profile.name()
        || case.expect.is_empty()
        || case.expect.len() != entry.declarations.len()
        || case
            .expect
            .iter()
            .zip(&entry.declarations)
            .any(|(item, decl)| {
                item.name != decl.name
                    || !names.insert(&item.name)
                    || !matches!(
                        (item.verdict.as_str(), item.witness.is_some()),
                        ("proved", false) | ("refuted", true)
                    )
            })
    {
        return Err(Error::new("invalid-case", &case.id));
    }
    Ok(())
}

pub fn run(profile: Profile, manifest: &Path, timeout: Duration) -> Result<Report> {
    let root = manifest.parent().unwrap_or(Path::new("."));
    let text = inputs::read(manifest)?;
    let manifest: Manifest = serde_json::from_str(&text)?;
    if manifest.schema != "js-lean.suite/1" || manifest.id.is_empty() || manifest.cases.is_empty() {
        return Err(Error::new(
            "invalid-suite",
            "expected a nonempty versioned manifest",
        ));
    }
    let mut cases = BTreeMap::new();
    for entry in manifest.cases {
        let path = inputs::beneath(root, &entry.path)?;
        let dir = path.parent().unwrap();
        let case_text = inputs::read(&path)?;
        let case: Case = serde_json::from_str(&case_text)?;
        validate(profile, &case, &entry)?;
        let source = inputs::beneath(dir, &case.source)?;
        let spec = inputs::beneath(dir, &case.contract)?;
        if cases
            .insert(
                case.id.clone(),
                (entry, case, source, spec, sha256(&case_text)),
            )
            .is_some()
        {
            return Err(Error::new("invalid-suite", "duplicate case ID"));
        }
    }
    let verify_build = profile.build(timeout)?;
    let replay_build = profile.build(timeout)?;
    let mut summary = Counts::default();
    let mut rows = Vec::new();
    let mut code = 0;
    for (id, (entry, case, source, spec, case_hash)) in cases {
        let dir = tempfile::tempdir()?;
        let bundle = dir.path().join("bundle");
        let input = Snapshot::load(&source, &spec)?;
        let checked = profile.verify(&verify_build, &input, &id, None, Some(&bundle))?;
        let mut replayed = false;
        let mut replay_resources = Value::Null;
        if checked.code < 2 {
            let (snapshot, tickets, digest) = profile.load(&bundle, Some((&source, &spec)))?;
            let replay = profile.replay(&replay_build, &snapshot, &id, &tickets, &digest)?;
            replayed = checked.same_evidence(&replay);
            replay_resources = replay.json["resources"].clone();
        }
        let ok = summary.compare(&entry, &case, &checked.json, replayed);
        if checked.code == 2 {
            code = 2;
        } else if !ok {
            code = code.max(1);
        }
        rows.push(
            json!({"id":id,"caseSha256":case_hash, "ok":ok,"replayed":replayed,
            "replayResources":replay_resources, "report":checked.json}),
        );
    }
    Ok(Report {
        code,
        json: json!({
            "schema":"js-lean.suite-report/1","suite":manifest.id,"manifestSha256":sha256(&text),
            "ok":code==0,"cases":rows,"kpi":summary,
            "decidedRate":(summary.proved+summary.refuted) as f64/summary.declared as f64,
        }),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> (Case, Entry, Value) {
        let case: Case =
            serde_json::from_str(include_str!("../examples/guarded.case.json")).unwrap();
        let mut manifest: Manifest =
            serde_json::from_str(include_str!("../examples/cases.json")).unwrap();
        let entry = manifest.cases.pop().unwrap();
        let mut claims = Vec::new();
        for (f, expect) in entry.declarations.iter().zip(&case.expect) {
            let mut row = json!({
                "caseId":case.id, "name":f.name,"functionId":format!("guarded.mjs:{}@{}",f.name,f.offset),
                "offset":f.offset, "exported":f.exported, "verdict":expect.verdict,
                "evidence":"lean-full-source",
            });
            if let Some(w) = &expect.witness {
                row["witness"] = w.clone()
            }
            claims.push(row);
        }
        (
            case,
            entry,
            json!({"claims":claims,"summary":{"declarations":3},"status":"refuted"}),
        )
    }

    #[test]
    fn missing_duplicate_and_unexpected_ids_fail_closed() {
        let (case, entry, base) = sample();
        validate(Profile::BigInt, &case, &entry).unwrap();
        assert!(Counts::default().compare(&entry, &case, &base, true));
        let mut missing = base.clone();
        missing["claims"].as_array_mut().unwrap().pop();
        let mut counts = Counts::default();
        assert!(!counts.compare(&entry, &case, &missing, true));
        assert_eq!(
            (
                counts.declared,
                counts.proved,
                counts.refuted,
                counts.unknown,
                counts.missing
            ),
            (3, 2, 0, 0, 1)
        );
        let mut extra = base.clone();
        extra["claims"]
            .as_array_mut()
            .unwrap()
            .push(base["claims"][1].clone());
        let mut counts = Counts::default();
        assert!(!counts.compare(&entry, &case, &extra, true));
        assert_eq!(counts.duplicates, 1);
        for (key, value) in [
            ("functionId", json!("other.mjs:quotient@0")),
            ("offset", json!(3)),
            ("exported", json!(true)),
        ] {
            let mut changed = base.clone();
            changed["claims"][0][key] = value;
            let mut counts = Counts::default();
            assert!(!counts.compare(&entry, &case, &changed, true));
            assert_eq!((counts.missing, counts.unexpected), (1, 1));
        }
    }

    #[test]
    fn wrong_verdict_witness_or_missing_replay_never_passes() {
        let (mut case, entry, mut base) = sample();
        assert!(!Counts::default().compare(&entry, &case, &base, false));
        base["claims"][2]["witness"]["args"] = json!(["1n"]);
        let mut counts = Counts::default();
        assert!(!counts.compare(&entry, &case, &base, true));
        assert_eq!(counts.refutation_matches, 0);
        base["claims"][2]["verdict"] = json!("proved");
        let mut counts = Counts::default();
        assert!(!counts.compare(&entry, &case, &base, true));
        assert_eq!(counts.false_accepts, 1);
        case.expect.clear();
        assert!(validate(Profile::BigInt, &case, &entry).is_err());
    }
}
