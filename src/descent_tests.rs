use crate::{Profile, Result, Snapshot, descent::Descent, inputs, whole_file::WholeFile};
use serde_json::json;
use std::{path::Path, time::Duration};

fn stride() -> Result<Snapshot> {
    Snapshot::load(
        Path::new("examples/stride.mjs"),
        Path::new("examples/stride.bad.descent.json"),
    )
}

#[test]
fn descent_checks_witness_minimality_and_reconstructs_saved_evidence() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let bundle = dir.path().join("proof");
    let build = Descent::build(Duration::from_secs(90))?;
    let input = stride()?;
    let result = Descent::verify(&build, &input, "stride", None, Some(&bundle))?;
    assert_eq!(result.code, 1, "{}", result.json);
    let claim = &result.json["claims"][0];
    assert_eq!(claim["stepBound"], json!({"perCall":18,"constant":8}));
    assert_eq!(
        claim["witness"],
        json!({
            "args":["8n"],"depth":2,"steps":44,"completion":{"return":"18n"},
            "lhs":"45n","rhs":"54n","minimal":true
        })
    );
    assert!(Profile::BigInt.load(&bundle, None).is_err());
    assert!(Profile::Values.load(&bundle, None).is_err());
    let (snapshot, mut tickets, digest) = Profile::Descent.load(&bundle, None)?;
    assert!(result.same_evidence(&Descent::replay(
        &build, &snapshot, "stride", &tickets, &digest
    )?));

    // Keep all file hashes consistent while claiming an earlier failure.
    tickets[0]["depth"] = json!(1);
    tickets[0]["sample"] = json!(["5n"]);
    tickets[0]["steps"] = json!(26);
    tickets[0]["actual"] = json!({"return":"11n"});
    tickets[0]["lhs"] = json!("30n");
    tickets[0]["rhs"] = json!("33n");
    let forged = dir.path().join("forged");
    inputs::save_with(&forged, &input, &tickets, Descent::identity())?;
    let (same, changed, hash) = Profile::Descent.load(&forged, None)?;
    let error = Descent::replay(&build, &same, "stride", &changed, &hash)
        .err()
        .unwrap();
    assert_eq!(error.code, "invalid-proof");

    // Fail closed on a changed progression, unsupported operator, or extra text.
    for (from, to, expected) in [
        ("x - 3n", "x - 4n", "precondition-mismatch"),
        ("x + stride", "x * stride", "unsupported-descent"),
    ] {
        let mut altered = input.clone();
        altered.source = input.source.replace(from, to);
        let rejected = dir.path().join(expected);
        let report = Descent::verify(&build, &altered, "test", None, Some(&rejected))?;
        assert_eq!(report.code, 2);
        assert_eq!(report.json["errors"][0]["code"], expected);
        assert_eq!(report.json["proofAudit"], json!({}));
        assert!(!rejected.exists());
    }
    let mut extra = input;
    extra
        .source
        .push_str("function unverified() { return 0n; }");
    let report = Descent::verify(&build, &extra, "test", None, None)?;
    assert_eq!(report.code, 2);
    assert_eq!(report.json["claims"], json!([]));
    assert_eq!(report.json["summary"]["unclassifiedFiles"], 1);
    Ok(())
}

#[test]
fn descent_does_not_offer_a_fixed_depth_budget() {
    let err = crate::dispatch(
        Profile::Descent,
        "verify",
        ["x.mjs", "--spec", "x.json", "--budget", "44"]
            .map(str::to_string)
            .to_vec(),
    )
    .err()
    .unwrap();
    assert_eq!(err.code, "usage");
}
