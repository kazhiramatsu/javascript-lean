// End-to-end regressions. These tests deliberately bypass case expectations
// when asking for evidence and use a fresh common build per test.
use crate::{Build, Report, Result, Snapshot, inputs, lean, report};
use serde_json::{Value, json};
use std::{fs, path::Path, time::Duration};

fn fixture() -> Result<Snapshot> {
    Snapshot::load(
        Path::new("examples/guarded.mjs"),
        Path::new("examples/guarded.spec.json"),
    )
}

fn verify(build: &Build, input: &Snapshot, budget: u32) -> Result<Report> {
    report::verify(build, input, "independent", budget, None)
}

fn rejected(result: &Report, code: &str) {
    assert_eq!(result.code, 2, "{}", result.json);
    assert_eq!(result.json["errors"][0]["code"], code, "{}", result.json);
    assert_ne!(result.json["status"], "proved");
}

fn build() -> Result<Build> {
    Build::new(Duration::from_secs(90))
}

#[test]
fn js_extension_uses_the_declared_module_goal() -> Result<()> {
    let build = build()?;
    let temp = tempfile::tempdir()?;
    let bundle = temp.path().join("proof");
    let src = Path::new("examples/esm/choice.js");
    let spec = Path::new("examples/esm/choice.spec.json");
    let input = Snapshot::for_bundle(src, spec, Some(&bundle))?;
    let result = report::verify(&build, &input, "choice", 128, Some(&bundle))?;
    assert_eq!(result.code, 0, "{}", result.json);
    assert_eq!(result.json["inputs"][0]["module"], "choice.js");
    assert_eq!(result.json["inputs"][0]["mode"], "strict-module");
    let (snapshot, tickets, digest) = inputs::load(&bundle, None)?;
    let replay = report::replay(&build, &snapshot, "choice", &tickets, &digest)?;
    assert_eq!(replay.code, 0);
    assert_eq!(result.json["inputs"], replay.json["inputs"]);
    assert_eq!(result.json["claims"], replay.json["claims"]);

    // Identical bytes cannot substitute a different source name or goal.
    let renamed = temp.path().join("choice.mjs");
    fs::write(&renamed, &input.source)?;
    let error = inputs::load(&bundle, Some((&renamed, spec))).err().unwrap();
    assert_eq!(error.code, "input-mismatch");
    let mut changed = input.clone();
    changed.module = "choice.mjs".into();
    rejected(&verify(&build, &changed, 128)?, "module-mismatch");
    changed = input.clone();
    changed.spec = input.spec.replace("strict-module", "script");
    rejected(&verify(&build, &changed, 128)?, "invalid-contract");
    Ok(())
}

#[test]
fn old_certificate_rejects_every_input_mutation() -> Result<()> {
    let build = build()?;
    let input = fixture()?;
    let temp = tempfile::tempdir()?;
    let bundle = temp.path().join("proof");
    let result = report::verify(&build, &input, "id", 128, Some(&bundle))?;
    assert_eq!(result.code, 1);
    let (original, tickets, digest) = inputs::load(&bundle, None)?;
    let replay = report::replay(&build, &original, "id", &tickets, &digest)?;
    for field in [
        "certificateSha256",
        "inputs",
        "claims",
        "proofAudit",
        "summary",
    ] {
        assert_eq!(result.json[field], replay.json[field]);
    }
    assert_eq!(replay.code, 1);
    assert_eq!(result.json["claims"][0]["exported"], false);
    assert_eq!(result.json["claims"][0]["preWitness"], json!(["1n"]));
    assert_eq!(
        result.json["claims"][2]["witness"],
        json!({"args":["0n"],"completion":{"throw":"RangeError"}})
    );
    assert_eq!(result.json["proofAudit"]["axioms"], json!(["propext"]));
    assert_eq!(result.json["observations"], json!([]));
    let js = temp.path().join("guarded.mjs");
    let contract = temp.path().join("input.json");
    let src = &input.source;
    let spec = &input.spec;
    for (label, raw, policy) in [
        ("one space", format!("{src} "), spec.clone()),
        (
            "implementation",
            src.replacen("42n", "43n", 1),
            spec.clone(),
        ),
        (
            "source name",
            src.replace("quotient", "helper"),
            spec.clone(),
        ),
        (
            "new function",
            format!("{src}function helper(y) {{ return y; }}"),
            spec.clone(),
        ),
        (
            "missing function",
            src.split("export function eager")
                .next()
                .unwrap()
                .to_owned(),
            spec.clone(),
        ),
        ("contract", src.clone(), spec.replacen("42n", "41n", 1)),
        ("contract space", src.clone(), format!("{spec} ")),
    ] {
        fs::write(&js, raw)?;
        fs::write(&contract, policy)?;
        let err = inputs::load(&bundle, Some((&js, &contract)))
            .err()
            .expect(label);
        assert_eq!(err.code, "input-mismatch", "{label}");
    }
    let manifest = bundle.join("certificate.json");
    let text = inputs::read(&manifest)?;
    for (key, replacement) in [
        (lean::GOAL, "False"),
        ("js-lean.certificate/1", "untrusted"),
        (&lean::model_id(), "other"),
    ] {
        fs::write(&manifest, text.replace(key, replacement))?;
        assert!(inputs::load(&bundle, None).is_err());
    }
    fs::write(&manifest, &text)?;
    fs::write(bundle.join("source.mjs"), format!("{src} "))?;
    assert!(inputs::load(&bundle, None).is_err());
    fs::write(bundle.join("source.mjs"), src)?;
    fs::write(bundle.join("contract.json"), spec.replace("42n", "99n"))?;
    assert!(inputs::load(&bundle, None).is_err());
    fs::write(bundle.join("contract.json"), spec)?;
    fs::write(bundle.join("injected.lean"), "unexpected data")?;
    assert!(inputs::load(&bundle, None).is_err());
    Ok(())
}

#[test]
fn replay_compares_current_inputs_even_outside_the_working_directory() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let js = temp.path().join("guarded.mjs");
    let contract = temp.path().join("current.json");
    let bundle = temp.path().join("bundle");
    let original = fixture()?;
    fs::write(&js, &original.source)?;
    fs::write(&contract, &original.spec)?;
    let mut current = Snapshot::for_bundle(&js, &contract, Some(&bundle))?;
    inputs::save(&bundle, &current, &[])?;
    inputs::load(&bundle, None)?;
    fs::write(&js, format!("{} ", original.source))?;
    assert_eq!(
        inputs::load(&bundle, None).err().unwrap().code,
        "input-mismatch"
    );
    fs::write(&js, &original.source)?;
    fs::write(&contract, format!("{} ", original.spec))?;
    assert_eq!(
        inputs::load(&bundle, None).err().unwrap().code,
        "input-mismatch"
    );

    let detached = temp.path().join("detached");
    current.paths = None;
    inputs::save(&detached, &current, &[])?;
    assert_eq!(
        inputs::load(&detached, None).err().unwrap().code,
        "inputs-required"
    );
    assert_eq!(
        inputs::load(&detached, Some((&js, &contract)))
            .err()
            .unwrap()
            .code,
        "input-mismatch"
    );
    fs::write(&contract, &original.spec)?;
    inputs::load(&detached, Some((&js, &contract)))?;
    Ok(())
}

#[test]
fn kernel_rejects_forged_proofs_even_when_the_input_digests_are_correct() -> Result<()> {
    let build = build()?;
    let input = fixture()?;
    let plan = build.inspect(&input, 128)?;
    let tickets = plan["proposals"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v["ticket"].clone())
        .collect::<Vec<_>>();
    assert!(build.check(&input, &tickets, None).is_ok());
    for (index, key, value) in [
        (0, "name", json!("missing")),
        (0, "sample", json!(["0n"])),
        (1, "offset", json!(45)),
        (1, "bound", json!(1)),
        (2, "actual", json!({"return":"0n"})),
        (2, "sample", json!(["1n"])),
    ] {
        let mut forged = tickets.clone();
        forged[index][key] = value;
        let dir = tempfile::tempdir()?;
        let bundle = dir.path().join("proof");
        inputs::save(&bundle, &input, &forged)?;
        let (same, data, _) = inputs::load(&bundle, None)?;
        let err = build.check(&same, &data, None).unwrap_err();
        assert_eq!(err.code, "proof-unchecked", "{index} {key}: {err:?}");
    }
    let mut forged = tickets.clone();
    forged[2]["actual"] = Value::Null;
    forged[2]["verdict"] = json!("proved");
    assert!(build.check(&input, &forged, None).is_err());
    assert!(build.check(&input, &tickets[..2], None).is_err());
    let mut swapped = tickets;
    swapped.swap(0, 1);
    assert!(build.check(&input, &swapped, None).is_err());
    Ok(())
}

#[test]
fn real_proofs_survive_renaming_reordering_and_whitespace() -> Result<()> {
    let build = build()?;
    let mut input = fixture()?;
    input.module = "other-file.mjs".into();
    input.source = input
        .source
        .replace("quotient", "divideBy")
        .replace("guarded", "safe")
        .replace("eager", "plain")
        .replace("42n", "909n")
        .replace("(x)", "(v)")
        .replace(" x;", " v;")
        .replace(" x &&", " v &&")
        .replace('\n', "\r\n");
    input.spec = input
        .spec
        .replace("guarded.mjs", "other-file.mjs")
        .replace("quotient", "divideBy")
        .replace("guarded", "safe")
        .replace("eager", "plain")
        .replace("42n", "909n")
        .replace("\"x\"", "\"v\"")
        .replace("$x", "$v");
    let mut json: Value = serde_json::from_str(&input.spec)?;
    json["functions"].as_array_mut().unwrap().reverse();
    input.spec = serde_json::to_string(&json)?;
    let result = verify(&build, &input, 128)?;
    assert_eq!(result.code, 1, "{}", result.json);
    let claims = result.json["claims"].as_array().unwrap();
    for (i, name) in ["divideBy", "safe", "plain"].iter().enumerate() {
        assert_eq!(claims[i]["name"], *name);
        assert_eq!(
            claims[i]["verdict"],
            if i == 2 { "refuted" } else { "proved" }
        );
    }
    assert_eq!(claims[1]["offset"], input.source.find("export").unwrap());

    let alternative = Snapshot{
        module:"switch.mjs".into(), paths:None,
        source:"export function f(b, a) { const y=b / 1n; return a ? i(y) : -3n; } function i(x){return x;} function fail(){return 0n/0n;}".into(),
        spec:json!({"schema":"js-lean.contract/1","module":"switch.mjs","mode":"strict-module","functions":[
           {"name":"i","pre":true,"args":{"x":"bigint"},"post":{"return":"$x"}},
           {"name":"f","pre":true,"args":{"a":"boolean","b":"bigint"},"post":{"return":["if","$a","$b","-3n"]}},
           {"name":"fail","pre":true,"args":{},"post":{"throw":"RangeError"}}]}).to_string(),
    };
    let valid = verify(&build, &alternative, 128)?;
    assert_eq!(valid.code, 0, "{}", valid.json);
    assert_eq!(valid.json["claims"][0]["params"], json!(["b", "a"]));
    Ok(())
}

#[test]
fn control_flow_budget_and_internal_contracts() -> Result<()> {
    let build = build()?;
    let input = fixture()?;
    let small = verify(&build, &input, 1)?;
    rejected(&small, "budget-exhausted");
    assert_eq!(small.json["summary"]["unknown"], 3);
    assert_eq!(small.json["summary"]["refuted"], 0);
    let partial = verify(&build, &input, 5)?;
    rejected(&partial, "budget-exhausted");
    assert_eq!(partial.json["summary"]["proved"], 1);
    assert_eq!(partial.json["summary"]["refuted"], 1);
    assert_eq!(partial.json["claims"][1]["verdict"], "unknown");
    assert_eq!(partial.json["proofAudit"]["goal"], lean::ONE);

    // Throwing exactly what the caller allows cannot justify a forbidden entry.
    let mut unsafe_call = input.clone();
    unsafe_call.source = unsafe_call
        .source
        .replace("x && quotient(x)", "quotient(0n)");
    let mut spec: Value = serde_json::from_str(&unsafe_call.spec)?;
    spec["functions"][1]["post"] = json!({"throw":"RangeError"});
    unsafe_call.spec = spec.to_string();
    let mut result = verify(&build, &unsafe_call, 128)?;
    rejected(&result, "call-precondition");
    assert_eq!(result.json["claims"][1]["verdict"], "unknown");
    crate::diagnostics::single(&mut result.json, &unsafe_call);
    crate::diagnostics::Options::default().enrich(&mut result);
    let call = result.json["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["code"] == "call-precondition")
        .unwrap();
    assert_eq!(call["kind"], "unknown");
    assert_eq!(
        call["primary"]["offset"],
        unsafe_call.source.find("quotient(0n)").unwrap()
    );
    assert_eq!(call["primary"]["underline"], "         ~~~~~~~~~~~~");
    assert_eq!(call["related"]["origin"], "contract");
    assert!(
        call["help"]
            .as_str()
            .unwrap()
            .contains("No counterexample was established")
    );
    assert_eq!(call["label"], "requires x !== 0n");
    assert_eq!(result.code, 2);
    let ops = Snapshot::load(
        Path::new("tests/operations.mjs"),
        Path::new("tests/operations.spec.json"),
    )?;
    let checked = verify(&build, &ops, 128)?;
    assert_eq!(checked.code, 0, "{}", checked.json);
    assert_eq!(checked.json["summary"]["proved"], 9);
    Ok(())
}

#[test]
fn specification_failures_and_unclassified_files_do_not_count_as_success() -> Result<()> {
    let build = build()?;
    let input = fixture()?;
    let original: Value = serde_json::from_str(&input.spec)?;
    for (name, mutate, expected) in [
        ("missing", 0, "missing-contract"),
        ("duplicate", 1, "duplicate-contract"),
        ("extra", 2, "extra-contract"),
        ("undeclared parameter", 3, "argument-mismatch"),
    ] {
        let mut spec = original.clone();
        let fs = spec["functions"].as_array_mut().unwrap();
        match mutate {
            0 => {
                fs.remove(0);
            }
            1 => fs.push(fs[0].clone()),
            2 => {
                let mut f = fs[0].clone();
                f["name"] = json!("other");
                fs.push(f);
            }
            _ => fs[0]["args"] = json!({"other":"bigint"}),
        }
        let result = verify(
            &build,
            &Snapshot {
                spec: spec.to_string(),
                ..input.clone()
            },
            128,
        )?;
        rejected(&result, expected);
        assert_eq!(result.json["summary"]["unknown"], 3, "{name}");
    }
    for (source, code) in [
        ("function f(x) { return obj.x; }", "unsupported-token"),
        (
            "function f(x) { return 0n && Date.now(); }",
            "unsupported-token",
        ),
        ("function f(x){return x;} garbage", "unsupported-syntax"),
        ("", "empty-module"),
    ] {
        let result = verify(
            &build,
            &Snapshot {
                source: source.into(),
                ..input.clone()
            },
            128,
        )?;
        rejected(&result, code);
        assert!(result.json["summary"]["declarations"].is_null());
        assert_eq!(result.json["summary"]["unclassifiedFiles"], 1);
        if let Some(offset) = source.find('.') {
            assert_eq!(result.json["errors"][0]["offset"], offset);
        }
    }
    for (pre, post, reason) in [
        (json!(false), json!({"return":"$x"}), "empty-precondition"),
        (
            json!(["ne", "$x", "$x"]),
            json!({"return":"$x"}),
            "empty-precondition",
        ),
        (
            json!(["ne", ["truncDiv", "1n", "$x"], "0n"]),
            json!({"return":"$x"}),
            "undefined-pre",
        ),
        (
            json!(true),
            json!({"return":["truncDiv","2n","0n"]}),
            "undefined-post",
        ),
        (
            json!(true),
            json!({"return":["truncDiv","2n","$x"]}),
            "undefined-post",
        ),
    ] {
        let spec = json!({"schema":"js-lean.contract/1","module":"f.mjs","mode":"strict-module","functions":[
            {"name":"f","args":{"x":"bigint"},"pre":pre,"post":post}]});
        let sample = Snapshot {
            source: "function f(x){return 0n/x;}".into(),
            module: "f.mjs".into(),
            spec: spec.to_string(),
            paths: None,
        };
        let result = verify(&build, &sample, 128)?;
        rejected(&result, reason);
        assert_eq!(result.json["summary"]["refuted"], 0);
    }
    Ok(())
}

#[test]
fn deadlines_paths_and_data_limits_are_enforced() -> Result<()> {
    let e = Build::new(Duration::from_millis(0)).err().unwrap();
    assert_eq!(e.code, "timeout");
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    assert!(inputs::beneath(dir, Path::new("../guarded.mjs")).is_err());
    assert!(inputs::beneath(dir, Path::new("/tmp/guarded.mjs")).is_err());
    let f = dir.join("raw.mjs");
    fs::write(&f, [0xff])?;
    assert_eq!(inputs::read(&f).unwrap_err().code, "invalid-utf8");
    fs::write(&f, vec![b' '; 65537])?;
    assert_eq!(inputs::read(&f).unwrap_err().code, "input-limit");
    #[cfg(unix)]
    {
        // A child that terminates itself produces no JavaScript completion.
        let error = lean::execute(
            std::process::Command::new("sh").args(["-c", "kill -TERM $$"]),
            dir,
            Duration::from_secs(5),
            "Replay",
        )
        .unwrap_err();
        assert_eq!(error.code, "interrupted");
        let result = report::failed(error);
        rejected(&result, "interrupted");
        assert_eq!(result.json["claims"], json!([]));
        std::os::unix::fs::symlink(&f, dir.join("indirect.mjs"))?;
        assert_eq!(
            inputs::read(&dir.join("indirect.mjs")).unwrap_err().code,
            "unsafe-path"
        );
        assert!(inputs::beneath(dir, Path::new("indirect.mjs")).is_err());
    }
    Ok(())
}
