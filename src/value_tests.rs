//! End-to-end checks with an audited common build and fresh jobs. These
//! tests never use the suite manifest to select a claim or verdict.
use crate::{Profile, Result, Snapshot, inputs, values::Values, whole_file::WholeFile};
use serde_json::json;
use std::{fs, path::Path, time::Duration};

fn sample(stem: &str) -> Result<Snapshot> {
    Snapshot::load(
        Path::new(&format!("examples/{stem}.mjs")),
        Path::new(&format!("examples/{stem}.spec.json")),
    )
}

#[test]
fn values_replay_binds_every_ticket_and_both_inputs() -> Result<()> {
    let build = Values::build(Duration::from_secs(90))?;
    let dir = tempfile::tempdir()?;
    let bundle = dir.path().join("proof");
    let input = sample("values")?;
    let result = Values::verify(&build, &input, "case", None, Some(&bundle))?;
    assert_eq!(result.code, 1, "{}", result.json);
    assert_eq!(
        result.json["summary"],
        json!({"proved":5,"refuted":2,"unknown":0,
        "declarations":7,"unclassifiedFiles":0})
    );
    let claims = &result.json["claims"];
    assert_eq!(claims[0]["exported"], false);
    assert_eq!(claims[1]["witness"]["args"], json!([{"utf16":[]}]));
    assert_eq!(
        claims[3]["witness"],
        json!({"args":[{"bits":"8000000000000000"}],
        "completion":{"return":{"bits":"0000000000000000"}},
        "expected":{"return":{"bits":"8000000000000000"}}})
    );
    assert_eq!(result.json["proofAudit"]["axioms"], json!(["propext"]));
    assert_eq!(
        result.json["proofAudit"]["fileTheorem"],
        "CheckedValues.file_result"
    );
    assert_eq!(result.json["resources"]["minimumSteps"], 4);
    assert!(inputs::load(&bundle, None).is_err());
    let (original, mut tickets, digest) = Profile::Values.load(&bundle, None)?;
    assert!(result.same_evidence(&Values::replay(
        &build, &original, "case", &tickets, &digest
    )?));

    let src = dir.path().join("values.mjs");
    let spec = dir.path().join("values.json");
    fs::write(&src, input.source.replacen("??", "||", 1))?;
    fs::write(&spec, &input.spec)?;
    assert!(Profile::Values.load(&bundle, Some((&src, &spec))).is_err());
    fs::write(&src, &input.source)?;
    fs::write(&spec, format!("{} ", input.spec))?;
    assert!(Profile::Values.load(&bundle, Some((&src, &spec))).is_err());

    // A valid envelope can still contain false evidence. Recreate a
    // canonical manifest with the correct digests but a forged signed zero.
    tickets[3]["actual"]["return"]["bits"] = json!("8000000000000000");
    let forged = dir.path().join("forged");
    inputs::save_with(&forged, &input, &tickets, Values::identity())?;
    let (same, changed, hash) = Profile::Values.load(&forged, None)?;
    let error = Values::replay(&build, &same, "case", &changed, &hash)
        .err()
        .unwrap();
    assert_eq!(error.code, "invalid-proof");
    Ok(())
}

#[test]
fn values_keep_blocked_empty_and_low_fuel_distinct() -> Result<()> {
    let build = Values::build(Duration::from_secs(90))?;
    let dir = tempfile::tempdir()?;
    let bundle = dir.path().join("proof");
    let input = sample("blocked-values")?;
    let result = Values::verify(&build, &input, "unknown", None, Some(&bundle))?;
    assert_eq!(result.code, 2, "{}", result.json);
    assert_eq!(result.json["errors"], json!([]));
    let rows = &result.json["claims"];
    assert_eq!(rows[0]["reason"]["code"], "prototype-lookup");
    assert_eq!(rows[0]["witness"]["completion"], json!({"lookup":"0"}));
    assert_eq!(rows[1]["reason"]["code"], "empty-domain");
    assert_eq!(rows[1]["stepBound"], 0);
    assert!(rows[1].get("preWitness").is_none());
    assert_eq!(rows[2]["verdict"], "proved");
    let (same, tickets, hash) = Profile::Values.load(&bundle, None)?;
    let replay = Values::replay(&build, &same, "unknown", &tickets, &hash)?;
    assert_eq!(replay.code, 2);
    for k in [
        "claims",
        "summary",
        "inputs",
        "proofAudit",
        "certificateSha256",
    ] {
        assert_eq!(result.json[k], replay.json[k]);
    }

    let valid = sample("guarded-values")?;
    let low = dir.path().join("low");
    let result = Values::verify(&build, &valid, "low", Some(3), Some(&low))?;
    assert_eq!(result.code, 2);
    assert_eq!(result.json["summary"]["proved"], 5);
    assert_eq!(result.json["summary"]["refuted"], 0);
    assert_eq!(
        result.json["claims"][4]["reason"],
        json!({"code":"budget-exhausted","required":4,"available":3})
    );
    assert_eq!(result.json["claims"][5]["bound"], 4);
    assert_eq!(result.json["claims"][5]["stepBound"], 3);
    assert_eq!(result.json["claims"][5]["verdict"], "proved");
    assert!(!low.exists());
    let enough = Values::verify(&build, &valid, "enough", Some(4), None)?;
    assert_eq!(enough.code, 0, "{}", enough.json);
    assert_eq!(enough.json["summary"]["proved"], 6);

    let mut invalid = valid.clone();
    invalid.spec = invalid.spec.replacen("strictLength", "maybeLength", 1);
    let duplicate = Values::verify(&build, &invalid, "dup", None, None)?;
    assert_eq!(duplicate.code, 2);
    assert_eq!(duplicate.json["errors"][0]["code"], "duplicate-contract");
    assert_eq!(duplicate.json["summary"]["unknown"], 6);
    assert_eq!(duplicate.json["proofAudit"], json!({}));
    invalid = valid;
    invalid
        .source
        .push_str("export function extra(s){return s;}");
    let missing = Values::verify(&build, &invalid, "missing", None, None)?;
    assert_eq!(missing.json["errors"][0]["code"], "missing-contract");
    assert_eq!(missing.json["summary"]["unknown"], 7);
    invalid.source.push('!');
    let syntax = Values::verify(&build, &invalid, "syntax", None, None)?;
    assert_eq!(syntax.code, 2);
    assert_eq!(syntax.json["summary"]["declarations"], json!(null));
    assert_eq!(syntax.json["summary"]["unclassifiedFiles"], 1);
    assert_eq!(syntax.json["claims"], json!([]));
    Ok(())
}
