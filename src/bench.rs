//! Local single-version baseline. Reuse only common Lean modules. Each
//! timed pair creates a new bundle and checks it in a separate process.
use crate::{Build, Error, Profile, Report, Result, Snapshot};
use serde_json::{Value, json};
use std::{path::Path, time::Instant};

fn distribution(mut times: Vec<u128>) -> Value {
    times.sort_unstable();
    let rank = |q: usize| times[(times.len() * q).div_ceil(100) - 1];
    json!({"p50Ms":rank(50),"p95Ms":rank(95)})
}

fn trial(
    profile: Profile,
    build: &Build,
    src: &Path,
    spec: &Path,
    original: &Snapshot,
) -> Result<(Value, u128, u128)> {
    let temp = tempfile::tempdir()?;
    let bundle = temp.path().join("proof");
    let start = Instant::now();
    let input = Snapshot::load(src, spec)?;
    if input.source != original.source || input.spec != original.spec {
        return Err(Error::new("input-mismatch", "benchmark input changed"));
    }
    let verification = profile.verify(build, &input, &input.module, None, Some(&bundle))?;
    let verify_ms = start.elapsed().as_millis();
    if verification.code == 2 {
        return Err(Error::new(
            "unknown",
            verification.json["errors"].to_string(),
        ));
    }
    let start = Instant::now();
    let (same, tickets, digest) = profile.load(&bundle, Some((src, spec)))?;
    let replay = profile.replay(build, &same, &same.module, &tickets, &digest)?;
    let replay_ms = start.elapsed().as_millis();
    if !verification.same_evidence(&replay) {
        return Err(Error::new("audit", "verification and replay differ"));
    }
    Ok((verification.json, verify_ms, replay_ms))
}

pub fn run(
    profile: Profile,
    build: &Build,
    src: &Path,
    spec: &Path,
    iterations: u32,
) -> Result<Report> {
    let input = Snapshot::load(src, spec)?;
    let (warm, _, _) = trial(profile, build, src, spec, &input)?;
    let mut samples = Vec::new();
    let mut verify = Vec::new();
    let mut replay = Vec::new();
    for i in 1..=iterations {
        match trial(profile, build, src, spec, &input) {
            Ok((report, v, r)) if report["certificateSha256"] == warm["certificateSha256"] => {
                samples.push(json!({"iteration":i,"verifyMs":v,"replayMs":r}));
                verify.push(v);
                replay.push(r);
            }
            Ok(_) => samples.push(json!({"iteration":i,"error":"changed certificate"})),
            Err(e) => samples.push(json!({"iteration":i,"error":e})),
        }
    }
    let failures = samples.len() - verify.len();
    let summary = if failures == 0 {
        json!({"verify":distribution(verify),"replay":distribution(replay),"fewerThan20Samples":iterations<20})
    } else {
        Value::Null
    };
    Ok(Report {
        code: if failures == 0 { 0 } else { 2 },
        json: json!({
            "schema":"js-lean.baseline/1","ok":failures==0,
            "run":warm["run"],"inputs":warm["inputs"],"claims":warm["claims"],
            "certificateSha256":warm["certificateSha256"],"coldMs":build.cold_ms,
            "warmups":1, "samples":samples,"failures":failures,"peakBytes":null,"summary":summary,
        }),
    })
}

#[test]
fn nearest_rank_percentiles() {
    assert_eq!(
        distribution((1..=20).rev().collect()),
        json!({"p50Ms":10,"p95Ms":19})
    );
    assert_eq!(distribution(vec![11]), json!({"p50Ms":11,"p95Ms":11}));
}
