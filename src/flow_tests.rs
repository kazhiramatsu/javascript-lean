use super::*;
use tempfile::tempdir;

fn check(build: &Build, cwd: &Path, proof: &str) -> Result<Audit> {
    Ok(check_proof(build, cwd, proof, false, Purpose::Total)?.0)
}

fn args(xs: &[&str]) -> Vec<String> {
    xs.iter().map(|x| x.to_string()).collect()
}

#[test]
fn flow_needs_an_explicit_action_and_proof_path() {
    for (command, invalid) in [
        ("verify", &["a.js", "--trusted-proof", "A.lean"][..]),
        ("replay", &["dir"]),
        ("check", &["a.js", "A.lean"]),
        ("partial", &["a.js", "A.lean"]),
        ("partial", &["a.js", "--out", "A.lean"]),
        ("check", &["a.js", "--partial", "--trusted-proof", "A.lean"]),
        ("check", &["a.js", "--out", "A.lean"]),
        ("refute", &["a.js", "--out", "A.lean"]),
        ("refute", &["a.js", "A.lean"]),
        ("init", &["a.js", "--trusted-proof", "A.lean"]),
        (
            "check",
            &["a.js", "--trusted-proof", "A.lean", "--bundle", "dir"],
        ),
        (
            "check",
            &[
                "a.js",
                "--trusted-proof",
                "A.lean",
                "--trusted-proof",
                "B.lean",
            ],
        ),
        ("init", &["a.js", "--out", "A.lean", "--timeout-ms", "0"]),
    ] {
        assert_eq!(request(command, args(invalid)).err().unwrap().code, "usage");
    }
    for (source, proof) in [
        ("a.json", "A.lean"),
        ("a.mjs", "A.olean"),
        ("a.js", "bundle.json"),
    ] {
        let err = request("check", args(&[source, "--trusted-proof", proof]))
            .err()
            .unwrap();
        assert_eq!(err.code, "unsupported-extension");
    }
}

#[test]
fn batch_requires_each_trusted_path() {
    for invalid in [
        &[][..],
        &["a.js"],
        &["a.js", "A.lean", "b.js", "B.lean"],
        &["a.js", "--out", "A.lean"],
        &[
            "a.js",
            "--trusted-proof",
            "A.lean",
            "b.js",
            "--out",
            "B.lean",
        ],
        &["--json", "--json", "--trusted-proof", "A.lean"],
        &["--manifest", "--trusted-proof", "A.lean"],
    ] {
        assert_eq!(batch_requests(args(invalid)).err().unwrap().code, "usage");
    }
}

#[test]
fn output_is_exclusive_and_inputs_are_snapshotted() -> Result<()> {
    let root = tempdir()?;
    let source = root.path().join("entry.js");
    let proof = root.path().join("My proof.lean");
    let src = source.to_str().unwrap();
    let out = proof.to_str().unwrap();
    let module = "export function f(x) { return x; }\r\n";
    let text = "import FlowInput\n-- A reviewed proof goes here.\n";
    fs::write(&source, module)?;

    let init = request(
        "init",
        args(&[src, "--out", out, "--timeout-ms", "2000", "--json"]),
    )?;
    assert!(init.trusted_proof.is_none());
    assert_eq!(init.timeout, Duration::from_secs(2));
    assert!(!proof.exists());
    assert!(write_template(&proof, " \n").is_err());
    assert!(!proof.exists());
    write_template(&proof, text)?;
    assert_eq!(
        write_template(&init.path, "replaced").unwrap_err().code,
        "output-exists"
    );
    assert_eq!(
        request("init", args(&[src, "--out", out]))
            .err()
            .unwrap()
            .code,
        "output-exists"
    );
    assert_eq!(fs::read_to_string(&proof)?, text);

    let checked = request("check", args(&[src, "--trusted-proof", out]))?;
    fs::write(&source, "new source")?;
    fs::write(&proof, "new proof")?;
    assert_eq!(checked.timeout, Duration::from_secs(90));
    assert_eq!(checked.input.module, "entry.js");
    assert_eq!(checked.input.source, module);
    assert_eq!(checked.trusted_proof.as_deref(), Some(text));
    Ok(())
}

#[test]
fn a_reported_counterexample_has_an_unambiguous_tag() -> Result<()> {
    for (template, goal) in [(REFUTE, REFUTE_GOAL), (GRAPH_REFUTE, GRAPH_REFUTE_GOAL)] {
        assert_eq!(gates(template)?, ["FlowInput.binding", goal]);
        assert_eq!(template.matches("ENTRY_SLOT").count(), 1);
        assert_eq!(template.matches("ISSUE_KIND").count(), 1);
    }
    assert_eq!(issue_proposal("3 precondition\n")?, (3, "precondition"));
    assert_eq!(issue_proposal("1 divergence")?, (1, "divergence"));
    for invalid in [
        "",
        "0 postcondition",
        "+2 divergence",
        "01 precondition",
        "1 unsupported",
        "1 pending",
        "1  precondition",
        "1 precondition\n1 postcondition",
        "1 postcondition\n\n",
        "1 precondition.extra",
        "9999999999999999999 divergence",
    ] {
        assert!(issue_proposal(invalid).is_err());
    }
    Ok(())
}

#[test]
fn proof_and_model_audits_are_separate_and_closed() -> Result<()> {
    assert!(!gates(AUDIT)?.is_empty());
    assert_eq!(gates(GRAPH_CHECK)?, GRAPH_GOALS);
    assert_eq!(gates(PARTIAL_CHECK)?, PARTIAL_GOALS);
    assert_eq!(gates(GRAPH_PARTIAL_CHECK)?, GRAPH_PARTIAL_GOALS);
    assert_eq!(GRAPH_INPUT.matches("-- DEPENDENCIES").count(), 1);
    assert_eq!(GRAPH_INPUT.matches("flowImage% 0").count(), 1);
    let requested = gates(CHECK)?;
    assert_eq!(requested.len(), GOALS.len());
    assert!(GOALS.iter().all(|g| requested.contains(g)));
    let inventory = "import Demo\n#print axioms Demo.source\n#print axioms Demo.steps\n";
    assert_eq!(gates(inventory)?, ["Demo.source", "Demo.steps"]);
    for invalid in [
        "",
        "#print axioms short",
        "#print axioms Demo.x\n#print axioms Demo.x",
    ] {
        assert!(gates(invalid).is_err());
    }
    let binding = "'FlowInput.binding' does not depend on any axioms";
    let result = "'CheckedFlow.module_result' depends on axioms: [propext]";
    assert!(lean::audit(&format!("{binding}\n{result}"), GOALS).is_ok());
    assert!(lean::audit(result, GOALS).is_err());
    assert!(
        lean::audit(
            &format!("{binding}\n{result}").replace("propext", "sorryAx"),
            GOALS
        )
        .is_err()
    );
    let failed = failed(Error::new("audit", "invalid proof"));
    assert_eq!(failed.code, 2);
    assert_eq!(failed.json["status"], "unknown");
    assert_eq!(failed.json["sandboxed"], false);
    assert_eq!(failed.json["trust"], TRUST);
    Ok(())
}

#[test]
fn graph_inputs_are_explicit_siblings_and_keep_their_order() -> Result<()> {
    let base = tempdir()?;
    let path = |s: &str| base.path().join(s).to_str().unwrap().to_owned();
    fs::create_dir(base.path().join("other"))?;
    for name in ["entry.js", "a.mjs", "b.js", "other/c.js", "Proof.lean"] {
        fs::write(path(name), name)?;
    }
    let query = |deps: &[&str]| {
        let mut args = vec![path("entry.js")];
        for d in deps {
            args.extend(["--with".to_owned(), path(d)]);
        }
        args.extend(["--trusted-proof".to_owned(), path("Proof.lean")]);
        request("check", args)
    };
    assert_eq!(query(&["entry.js"]).err().unwrap().code, "flow-duplicate");
    assert_eq!(
        query(&["a.mjs", "a.mjs"]).err().unwrap().code,
        "flow-duplicate"
    );
    assert_eq!(query(&["other/c.js"]).err().unwrap().code, "flow-path");
    let req = query(&["b.js", "a.mjs"])?;
    fs::write(path("a.mjs"), "changed")?;
    assert_eq!(req.dependencies[0].module, "b.js");
    assert_eq!(req.dependencies[1].source, "a.mjs");
    assert_eq!(sources(&req)[2]["sourceSha256"], sha256("a.mjs"));
    Ok(())
}

// One private job directory per check. The shared model and its audits
// are read-only by this point. Only the hosted suite fans out.
const HOSTED_FIXTURE_WORKERS: usize = 4;
fn each_fixture<T: Sync>(
    items: &[T],
    workers: usize,
    check: impl Fn(&T) -> Result<()> + Sync,
) -> Result<()> {
    let workers = workers.min(items.len());
    if workers <= 1 {
        return items.iter().try_for_each(check);
    }
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let run = || -> Result<()> {
        while let Some(item) = items.get(next.fetch_add(1, Ordering::Relaxed)) {
            check(item)?;
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let peers = (1..workers).map(|_| scope.spawn(run)).collect::<Vec<_>>();
        let mut result = run();
        for peer in peers {
            result = result.and(peer.join().expect("Flow regression worker panicked"));
        }
        result
    })
}

#[test]
fn every_fixture_is_checked_once_and_errors_propagate() -> Result<()> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    for workers in [1, 2, HOSTED_FIXTURE_WORKERS] {
        for count in [0, 1, 2, 3, 4, 5, 17] {
            let visits = (0..count).map(|_| AtomicUsize::new(0)).collect::<Vec<_>>();
            each_fixture(&visits, workers, |seen| {
                seen.fetch_add(1, Ordering::Relaxed);
                Ok(())
            })?;
            assert!(visits.iter().all(|n| n.load(Ordering::Relaxed) == 1));
        }
        for failed in 0..5 {
            let result = each_fixture(&[0, 1, 2, 3, 4], workers, |&i| {
                if failed == i {
                    return Err(Error::new("fixture", "expected failure"));
                }
                Ok(())
            });
            assert_eq!(result.unwrap_err().code, "fixture");
        }
    }
    Ok(())
}

// The CLI checks proofs in fresh job directories. Exercise the same
// per-job path with a shared build so the negative controls stay cheap.
#[test]
fn inference_binds_the_full_source_and_model() -> Result<()> {
    let (timeout, input) = infer_request(args(&[
        "examples/flow/arithmetic.mjs",
        "--timeout-ms",
        "4000",
        "--json",
    ]))?;
    assert_eq!(input.module, "arithmetic.mjs");
    assert_eq!(timeout, Duration::from_secs(4));
    for invalid in [
        &["a.js", "--trusted-proof", "Anything.lean"][..],
        &["a.js", "--out", "Anything.lean"],
        &["a.js", "--with", "b.js"],
        &["a.js", "b.js"],
        &["a.js", "--timeout-ms", "0"],
    ] {
        assert_eq!(infer_request(args(invalid)).err().unwrap().code, "usage");
    }
    assert_ne!(model_id(true), model_id(false));
    assert_eq!(gates(INFER)?, INFER_GOALS);
    assert!(gates(INTEGER_AUDIT)?.contains(&INTEGER_GATE));
    let audit = INFER_GOALS
        .iter()
        .map(|name| format!("'{name}' does not depend on any axioms\n"))
        .collect::<String>();
    let claims = json!({
        "depth":256, "source":"source",
        "functions":[{"name":"f", "parameters":["x"],"exported":true,"expression":"x"}]
    });
    let output = format!("{audit}inferred {claims}\n");
    inference_receipt(&output, "source")?;
    assert!(inference_receipt(&output, "changed").is_err());
    assert!(inference_receipt(&output, "source\n").is_err());
    assert!(inference_receipt(&format!("inferred {claims}"), "source").is_err());
    assert!(inference_receipt(&format!("{output}inferred {claims}"), "source").is_err());
    let mut invalid = claims;
    invalid["functions"][0]["expression"] = json!("f(?)");
    assert!(inference_receipt(&format!("{audit}inferred {invalid}"), "source").is_err());
    invalid["functions"][0]["expression"] = json!("x");
    invalid["functions"][0]["body"] = json!("return x;");
    assert!(inference_receipt(&format!("{audit}inferred {invalid}"), "source").is_err());
    invalid["functions"][0]
        .as_object_mut()
        .unwrap()
        .remove("expression");
    invalid["functions"][0]["body"] = json!("return (x ? 1n : 2n);");
    inference_receipt(&format!("{audit}inferred {invalid}"), "source")?;
    invalid["functions"][0]["body"] = json!("x ??= (y ? 1n : 2n); return x;");
    inference_receipt(&format!("{audit}inferred {invalid}"), "source")?;
    invalid["functions"][0]["body"] = json!("return (x ?? (x = 42n));");
    inference_receipt(&format!("{audit}inferred {invalid}"), "source")?;
    invalid["functions"][0]["body"] = json!("x ??= ?; return x;");
    assert!(inference_receipt(&format!("{audit}inferred {invalid}"), "source").is_err());
    invalid["functions"][0]["body"] = json!("<unsupported>");
    assert!(inference_receipt(&format!("{audit}inferred {invalid}"), "source").is_err());
    invalid["functions"][0]["body"] = json!("return x;");
    let f = invalid["functions"][0].clone();
    invalid["functions"] = json!([f, f]);
    assert!(inference_receipt(&format!("{audit}inferred {invalid}"), "source").is_err());
    invalid["functions"] = json!([]);
    assert!(inference_receipt(&format!("{audit}inferred {invalid}"), "source").is_err());
    Ok(())
}

fn check_argument_contracts(build: &Build) -> Result<()> {
    let mut positive = request(
        "check",
        args(&[
            "examples/flow/guarded-arguments.mjs",
            "--trusted-proof",
            "examples/flow/GuardedArguments.lean",
        ]),
    )?;
    assert_eq!(one(build, &positive)?["goal"], GOAL);
    positive.input.source = positive.input.source.replace("x ||= 1n", "x &&= 1n");
    assert!(one(build, &positive).is_err());
    for (proof, reason) in [
        ("examples/flow/DeniedArgument.lean", "precondition"),
        ("examples/flow/WrongAnswer.lean", "postcondition"),
    ] {
        let mut req = request(
            "refute",
            args(&[
                "examples/flow/unsafe-arguments.mjs",
                "--trusted-proof",
                proof,
            ]),
        )?;
        let evidence = single_report(build, Instant::now(), "refute", &req)?;
        assert_eq!(evidence.code, 1);
        assert_eq!(evidence.json["goal"], REFUTE_GOAL);
        assert_eq!(
            evidence.json["counterexample"],
            json!({"entry":1, "reason":reason})
        );
        let mark = &evidence.json["diagnostics"][0]["primary"];
        let text = &req.input.source[mark["offset"].as_u64().unwrap() as usize
            ..mark["endOffset"].as_u64().unwrap() as usize];
        assert_eq!(
            text,
            if reason == "postcondition" {
                "divide(x &&= 1n)"
            } else {
                "normalized"
            }
        );
        // A successful base-model inference does not authorize a
        // counterexample once the actual argument has been corrected.
        req.input.source = req.input.source.replace("x &&= 1n", "x ||= 1n");
        assert!(infer(build, &req.input, Instant::now()).is_ok());
        assert!(one(build, &req).is_err());
    }
    Ok(())
}

fn check_inference(build: &mut Build) -> Result<()> {
    let mut req = request(
        "check",
        args(&[
            "examples/flow/arithmetic.mjs",
            "--trusted-proof",
            "examples/flow/Arithmetic.lean",
        ]),
    )?;
    assert!(!build.gates.contains_key(INTEGER_GATE));
    enable_integers(build)?;
    assert!(build.gates.contains_key(INTEGER_GATE));
    let report = infer(build, &req.input, Instant::now())?;
    assert_eq!(report.json["goal"], INFER_GOAL);
    assert_eq!(
        report.json["proofAudit"].as_object().unwrap().len(),
        INFER_GOALS.len()
    );
    assert_eq!(report.json["executedTrustedProof"], false);
    assert_eq!(report.json["inference"]["checkedUserSpecification"], false);
    assert_eq!(report.json["sourceSha256"], sha256(&req.input.source));
    assert_eq!(report.json["modelSha256"], model_id(true));
    let functions = report.json["inference"]["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 5);
    assert_eq!(functions[1]["name"], "identity");
    assert_eq!(functions[1]["exported"], false);
    assert_eq!(functions[3]["parameters"], json!(["n", "d"]));
    assert_eq!(functions[3]["expression"], "(d && (n / d))");
    assert_eq!(one(build, &req)?["goal"], GOAL);
    // The mutant still has a correct inferred contract. It must fail
    // the independent short-circuit requirement for a zero divisor.
    req.input.source = req.input.source.replace("d && n", "d || n");
    assert!(infer(build, &req.input, Instant::now()).is_ok());
    assert!(one(build, &req).is_err());

    let (_, helpers) = infer_request(args(&["examples/flow/helpers.mjs"]))?;
    let report = infer(build, &helpers, Instant::now())?;
    let inferred = &report.json["inference"];
    assert_eq!(inferred["directCalls"], "acyclic-in-module");
    assert_eq!(inferred["argumentEvaluation"], "left-to-right");
    let functions = inferred["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 7);
    assert_eq!(functions[0]["expression"], "(twice(divide(x)) + 1n)");
    assert_eq!(functions[1]["expression"], "(x && quotient(x))");
    assert_eq!(functions[3]["expression"], "first((+x), divide(0n))");
    assert_eq!(functions[6]["name"], "divide");
    assert_eq!(functions[6]["exported"], false);

    let mut domains = request(
        "check",
        args(&[
            "examples/flow/domains.mjs",
            "--trusted-proof",
            "examples/flow/Domains.lean",
        ]),
    )?;
    assert_eq!(one(build, &domains)?["goal"], GOAL);
    // Without the guard the helper receives zero on a reachable path.
    domains.input.source = domains.input.source.replace("x && divide(x)", "divide(x)");
    assert!(infer(build, &domains.input, Instant::now()).is_ok());
    assert!(one(build, &domains).is_err());

    let mut guarded = request(
        "check",
        args(&[
            "examples/flow/guarded-locals.mjs",
            "--trusted-proof",
            "examples/flow/GuardedLocals.lean",
        ]),
    )?;
    let report = infer(build, &guarded.input, Instant::now())?;
    let functions = &report.json["inference"]["functions"];
    assert_eq!(
        functions[0]["body"],
        "if ((x === 0n)) { return 0n; } const q = divide(x); return q;"
    );
    assert!(functions[0].get("expression").is_none());
    assert_eq!(
        functions[1]["body"],
        "const y = ((x < 0n) ? (-x) : x); return y;"
    );
    assert_eq!(functions[2]["expression"], "((+x), divide(0n))");
    assert_eq!(one(build, &guarded)?["goal"], GOAL);
    guarded.input.source = guarded.input.source.replace("x === 0n", "x !== 0n");
    assert!(infer(build, &guarded.input, Instant::now()).is_ok());
    assert!(one(build, &guarded).is_err());

    let (_, locals) = infer_request(args(&["examples/flow/locals.mjs"]))?;
    let report = infer(build, &locals, Instant::now())?;
    assert_eq!(
        report.json["inference"]["functions"][0]["body"],
        "const y = twice(x); let z = (y + 3n); return twice(z);"
    );

    let mut writes = request(
        "check",
        args(&[
            "examples/flow/guarded-writes.mjs",
            "--trusted-proof",
            "examples/flow/GuardedWrites.lean",
        ]),
    )?;
    let report = infer(build, &writes.input, Instant::now())?;
    let functions = &report.json["inference"]["functions"];
    assert_eq!(functions[0]["body"], "x ||= 1n; return divide(x);");
    assert_eq!(
        functions[1]["body"],
        "const y = 0n; y &&= divide(0n); y ??= divide(0n); return x;"
    );
    assert_eq!(one(build, &writes)?["goal"], GOAL);
    writes.input.source = writes.input.source.replace("x ||= 1n", "x &&= 1n");
    assert!(infer(build, &writes.input, Instant::now()).is_ok());
    assert!(one(build, &writes).is_err());

    for (file, first) in [
        (
            "examples/flow/blocks.mjs",
            "let y = x; { let z = 2n; y += z; { let y = z; y += 3n; z = y; } y += z; } return y;",
        ),
        (
            "examples/flow/writes.mjs",
            "let y = x; y = twice(y); if ((x < 0n)) y = (-y); return y;",
        ),
        (
            "examples/flow/updates.mjs",
            "let y = x; y += 3n; y++; --y; return y;",
        ),
    ] {
        let (_, input) = infer_request(args(&[file]))?;
        let report = infer(build, &input, Instant::now())?;
        assert_eq!(report.json["inference"]["functions"][0]["body"], first);
    }

    check_argument_contracts(build)?;
    let (_, effects) = infer_request(args(&["examples/flow/action-values.mjs"]))?;
    let report = infer(build, &effects, Instant::now())?;
    let functions = &report.json["inference"]["functions"];
    assert_eq!(functions[0]["expression"], "(x++ + ++x)");
    assert_eq!(functions[1]["expression"], "((x += (x = 5n)) + x)");
    assert_eq!(functions[2]["expression"], "subtract(x++, ++x)");
    assert_eq!(functions[5]["body"], "const y = 0n; return (y = (5n / x));");

    for source in [
        "function f(x) { return x + 1; }",
        "function f(x) { return y++; }",
        "function f(x) { let y = y++; return y; }",
        "function f(x) { return g(x++, y++); } function g(x) { return x; }",
        "function f(x) { return h(x); }",
        "function f(x) { const a = b; const b = x; return a; }",
        "function f(x) { if (x) { return x; } }",
        "function f(x) { return x ? x : external(x); }",
        "function f(x) { return g(x); } function g(x) { return f(x); }",
        "function f(x) { return x; } function g(f) { return f(1n); }",
        "function f(x) { return x; } function g() { return f(); }",
        "function f(x) { return x ** x; }",
        "function f(x) { return x << 4097n; }",
        "function f(x) { return x; } function unused(x) { y = 0n; return x; }",
        "function f(x) { x += unknown(x); return x; }",
        "function f(x) { ++y; return x; }",
        "function f(x) { { x++; let x = 2n; } return x; }",
        "function f(x) { { let y = x; } return y; }",
        "function f(x) { x *= 1; return x; }",
    ] {
        req.input.source = source.into();
        assert!(infer(build, &req.input, Instant::now()).is_err());
    }
    Ok(())
}

fn check_partial(build: &Build) -> Result<()> {
    let sample = [
        "examples/flow/partial.mjs",
        "--trusted-proof",
        "examples/flow/Partial.lean",
    ];
    let req = request("partial", args(&sample))?;
    let report = single_report(build, Instant::now(), "partial", &req)?;
    assert_eq!(report.code, 0);
    let data = &report.json;
    assert_eq!(data["command"], "partial");
    assert_eq!(data["status"], "partial-correctness");
    assert_eq!(data["goal"], PARTIAL_GOAL);
    assert_eq!(data["terminationProved"], false);
    assert_eq!(data["prefixSafetyProved"], true);
    assert!(data["proofAudit"][PARTIAL_GOAL].is_array());
    assert!(data["proofAudit"].get(GOAL).is_none());

    // The same source and contracts refute total verification at zero.
    let witness = one(build, &request("refute", args(&sample))?)?;
    assert_eq!(
        witness["counterexample"],
        json!({"entry":3,"reason":"divergence"})
    );
    assert!(one(build, &request("check", args(&sample))?).is_err());

    // A changed helper invalidates the file even if all exports are unchanged.
    let mut altered = request("partial", args(&sample))?;
    altered.input.source = altered.input.source.replace("120n", "121n");
    assert!(one(build, &altered).is_err());
    let mut assumed = request("partial", args(&sample))?;
    assumed.trusted_proof = Some(
        "import FlowInput\nnamespace UserProof\nopen JsProof.Flow\ndef contracts : Contracts := []\naxiom checked : Partial.Checked FlowInput.program contracts\nend UserProof\n".into()
    );
    assert_eq!(one(build, &assumed).unwrap_err().code, "audit");

    let mut linked = request(
        "partial",
        args(&[
            "examples/flow/ping.mjs",
            "--with",
            "examples/flow/pong.mjs",
            "--trusted-proof",
            "examples/flow/PingPong.lean",
        ]),
    )?;
    let result = one(build, &linked)?;
    assert_eq!(result["goal"], GRAPH_PARTIAL_GOAL);
    assert_eq!(result["sources"].as_array().unwrap().len(), 2);
    assert_eq!(result["terminationProved"], false);
    assert!(result["proofAudit"][GRAPH_PARTIAL_GOAL].is_array());
    linked.dependencies[0].source = linked.dependencies[0].source.replace("x - 1n", "x + 1n");
    assert!(one(build, &linked).is_err());
    Ok(())
}

// Keep this independent of the full Flow build. The package check also
// exercises the real pinned compiler's JSON protocol on every driver edit.
#[test]
fn package_trusted_proof_diagnostic_uses_the_reviewed_file_only() -> Result<()> {
    let build = Build::for_modules(
        Duration::from_secs(90),
        &[(
            "DiagnosticInput",
            "theorem diagnosticInput : True := True.intro\n",
        )],
        "import DiagnosticInput\n#print axioms diagnosticInput\n",
        &["diagnosticInput"],
    )?;
    let job = build.job(&Snapshot {
        module: "test.mjs".into(),
        source: String::new(),
        spec: String::new(),
        paths: None,
    })?;
    compile(
        &build,
        job.path(),
        "UserProof",
        "import DiagnosticInput\ntheorem ok : True := diagnosticInput\n",
    )?;
    let text = "import DiagnosticInput\r\n/- 🎲 -/ def checkMe : Bool := missingProofName\r\n";
    let error = compile(&build, job.path(), "UserProof", text).unwrap_err();
    let path = Path::new("proofs/Check.lean");
    let error = proof_error(error, path);
    assert_eq!(error.code, "flow-proof", "{error:?}");
    let mark = error.location.as_ref().unwrap();
    assert_eq!(mark.origin, "proof");
    assert_eq!(mark.file, "proofs/Check.lean");
    assert_eq!(mark.module, "Check.lean");
    assert_eq!(mark.line, 2);
    assert_eq!(&text[mark.offset..mark.end_offset], "missingProofName");
    let mut report = failed(error);
    let options = crate::diagnostics::Options::parse(&mut args(&[
        "flow",
        "check",
        "js/test.mjs",
        "--trusted-proof",
        "proofs/Check.lean",
        "--human",
    ]))?;
    options.enrich(&mut report);
    let rendered = options.human_report(&report);
    println!("{rendered}");
    assert!(rendered.contains("proofs/Check.lean:2:"));
    assert!(rendered.contains("unknown name in the proof"));
    assert!(!rendered.contains("js/test.mjs"));
    assert_eq!(report.json["diagnostics"][0]["kind"], "unknown");
    assert_eq!(report.code, 2);
    assert!(!report.json.to_string().contains("UserProof.lean"));
    assert!(!report.json.to_string().contains("leanDetails"));
    Ok(())
}

fn check_diagnostic_readers(build: &Build) -> Result<()> {
    // These projections run separately from the binding and proof goals.
    for (name, model, audit) in [
        (
            "FlowIssueSite",
            ISSUE_SITE,
            include_str!("../lean/FlowIssueSiteAudit.lean"),
        ),
        (
            "FlowParseSite",
            PARSE_SITE,
            include_str!("../lean/FlowParseSiteAudit.lean"),
        ),
    ] {
        let dir = tempdir()?;
        fs::write(dir.path().join("lean-toolchain"), lean::TOOLCHAIN)?;
        compile(build, dir.path(), name, model)?;
        let file = format!("./{name}Audit.lean");
        fs::write(dir.path().join(&file), audit)?;
        let output = build.lean(dir.path(), &format!("{name}Audit"), &[&file])?;
        lean::audit(&output, &gates(audit)?)?;
    }
    let mut broken = request(
        "check",
        args(&[
            "examples/flow/identity.mjs",
            "--trusted-proof",
            "examples/flow/Identity.lean",
        ]),
    )?;
    broken.input.source =
        "// 日本語\r\nexport function id(x) {\r\n  const y;\r\n  return x;\r\n}".into();
    let error = one(build, &broken).unwrap_err();
    assert_eq!(error.code, "flow-syntax", "{error:?}");
    let mut report = failed(error);
    let options = crate::diagnostics::Options::parse(&mut args(&[
        "flow",
        "check",
        "examples/flow/identity.mjs",
        "--human",
    ]))?;
    options.enrich(&mut report);
    assert_eq!(report.code, 2);
    assert_eq!(report.json["status"], "unknown");
    let output = options.human_report(&report);
    println!("{output}");
    assert!(output.contains("examples/flow/identity.mjs:3:10"));
    assert!(output.contains("~  const needs an initializer"));
    assert!(!report.json.to_string().contains("FlowInput.lean"));
    assert!(!report.json.to_string().contains("FlowParseDiagnostic.lean"));

    // The entry parses. Only the second included file has the invalid character.
    let mut bad_graph = request(
        "check",
        args(&[
            "examples/flow/linked.mjs",
            "--with",
            "examples/flow/ratio.mjs",
            "--with",
            "examples/flow/invoke.mjs",
            "--trusted-proof",
            "examples/flow/Linked.lean",
        ]),
    )?;
    bad_graph.dependencies[1].source =
        "// dependency\nexport function invoke(x) {return @;}".into();
    let error = one(build, &bad_graph).unwrap_err();
    assert_eq!(error.code, "flow-token", "{error:?}");
    let at = error.location.as_ref().unwrap();
    assert_eq!(at.module, "invoke.mjs");
    assert_eq!(
        at.offset,
        bad_graph.dependencies[1].source.find('@').unwrap()
    );
    assert_eq!(at.line, 2);
    assert!(error.lean_details.is_some());

    // The first dependency now fails without a token. The later @ must
    // not become its location and the proof must remain unexecuted.
    bad_graph.dependencies[0].source = "export function ratio(x) {return typo;}".into();
    let error = one(build, &bad_graph).unwrap_err();
    assert_eq!(error.code, "flow-free", "{error:?}");
    assert_eq!(error.source_module.as_deref(), Some("ratio.mjs"));
    assert!(error.location.is_none());

    bad_graph.dependencies[0].source =
        "// 日本語\r\nexport function ratio(x) {return x;\r\n".into();
    let error = one(build, &bad_graph).unwrap_err();
    assert_eq!(error.code, "flow-syntax", "{error:?}");
    let at = error.location.as_ref().unwrap();
    assert_eq!(at.module, "ratio.mjs");
    assert_eq!(at.offset, bad_graph.dependencies[0].source.len());
    assert_eq!((at.end_offset, at.line, at.column), (at.offset, 3, 1));

    broken.input.source = "export function id(x) {return x;} /* open".into();
    let error = one(build, &broken).unwrap_err();
    assert_eq!(error.code, "flow-comment", "{error:?}");
    let mark = error.location.unwrap();
    assert_eq!(mark.offset, broken.input.source.len());
    assert_eq!(mark.end_offset, mark.offset);
    assert_eq!(mark.underline.trim(), "~");
    Ok(())
}

fn check_refutations(build: &Build) -> Result<()> {
    let source = [
        "examples/flow/unguarded.mjs",
        "--trusted-proof",
        "examples/flow/Unguarded.lean",
    ];
    for (input, entry, reason, goal) in [
        (&source[..], 3, "precondition", REFUTE_GOAL),
        (
            &[
                "examples/flow/loop.mjs",
                "--trusted-proof",
                "examples/flow/Loop.lean",
            ][..],
            1,
            "divergence",
            REFUTE_GOAL,
        ),
        (
            &[
                "examples/flow/linked.mjs",
                "--with",
                "examples/flow/ratio.mjs",
                "--with",
                "examples/flow/invoke.mjs",
                "--trusted-proof",
                "examples/flow/Mistaken.lean",
            ][..],
            1,
            "postcondition",
            GRAPH_REFUTE_GOAL,
        ),
    ] {
        let req = request("refute", args(input))?;
        let mut evidence = single_report(build, Instant::now(), "refute", &req)?;
        assert_eq!(evidence.code, 1);
        let mut cli = args(&["flow", "refute"]);
        cli.extend(args(input));
        let options = crate::diagnostics::Options::parse(&mut cli)?;
        options.enrich(&mut evidence);
        let row = evidence.json;
        let note = &row["diagnostics"][0];
        let name = match reason {
            "precondition" => "unguarded",
            "postcondition" => "safe",
            _ => "loop",
        };
        assert_eq!(note["kind"], "counterexample");
        assert_eq!(note["code"], format!("flow-{reason}"));
        assert_eq!(note["function"], name);
        assert!(note["message"].as_str().unwrap().contains(name));
        assert_eq!(note["label"], "Execution starts here");
        assert_eq!(note["primary"]["file"], input[0]);
        let start =
            req.input.source.find(&format!("function {name}(")).unwrap() + "function ".len();
        assert_eq!(note["primary"]["offset"], start);
        assert_eq!(note["primary"]["endOffset"], start + name.len());
        assert_eq!(row["command"], "refute");
        assert_eq!(row["status"], "refuted");
        assert_eq!(row["ok"], false);
        assert_eq!(row["goal"], goal);
        assert_eq!(
            row["counterexample"],
            json!({"entry":entry, "reason":reason})
        );
        assert!(row["proofAudit"][goal].is_array());
        assert!(row["proofAudit"]["FlowInput.binding"].is_array());
        assert_eq!(
            row["sources"].as_array().unwrap().len(),
            req.dependencies.len() + 1
        );
    }
    // Proofs of success and failure are disjoint. A positive run cannot
    // satisfy the counterexample checker and vice versa.
    assert!(one(build, &request("check", args(&source))?).is_err());
    assert!(
        one(
            build,
            &request(
                "refute",
                args(&[
                    "examples/flow/identity.mjs",
                    "--trusted-proof",
                    "examples/flow/Identity.lean",
                ])
            )?
        )
        .is_err()
    );
    let mut fixed = request("refute", args(&source))?;
    fixed.input.source = fixed.input.source.replace(
        "return apply(quotient, x);",
        "if (x === 0n) { return 0n; } return apply(quotient, x);",
    );
    assert!(one(build, &fixed).is_err());

    // UserProof is unchanged apart from the proposed receipt. Neither a
    // wrong declaration slot nor a different violation may be reported.
    for (from, to) in [
        ("def entry := 3", "def entry := 2"),
        (
            "def issue := Issue.precondition",
            "def issue := Issue.postcondition",
        ),
    ] {
        let mut altered = request("refute", args(&source))?;
        let proof = altered.trusted_proof.as_mut().unwrap();
        *proof = proof
            .replace(
                "theorem counterexample : Counterexample program contracts entry issue",
                "theorem counterexample : Counterexample program contracts 3 .precondition",
            )
            .replace(
                "abbrev request := entryCall entry",
                "abbrev request := entryCall 3",
            )
            .replace(from, to);
        assert!(proof.contains(to));
        assert!(one(build, &altered).is_err());
    }
    Ok(())
}

#[test]
fn kernel_accepts_only_bound_files_with_all_contracts() -> Result<()> {
    let mut build = Build::for_modules(Duration::from_secs(90), MODEL, AUDIT, &gates(AUDIT)?)?;
    // Long fixtures use two closed kernel equalities. The staging tactic is
    // test-only and the equality that joins them is audited once per build.
    const STAGING_AUDIT: &str =
        "import FlowStaging\n#print axioms JsProof.Flow.TestStage.checked\n";
    build.add_modules(
        &[("FlowStaging", include_str!("../tests/FlowStaging.lean"))],
        STAGING_AUDIT,
        &gates(STAGING_AUDIT)?,
    )?;
    let fixtures = [
        (
            "FlowPrimitiveTests",
            include_str!("../tests/FlowPrimitiveTests.lean"),
        ),
        (
            "FlowSourceTests",
            include_str!("../tests/FlowSourceTests.lean"),
        ),
        (
            "FlowGraphTests",
            include_str!("../tests/FlowGraphTests.lean"),
        ),
        (
            "FlowArrayTests",
            include_str!("../tests/FlowArrayTests.lean"),
        ),
        (
            "FlowClosureTests",
            include_str!("../tests/FlowClosureTests.lean"),
        ),
        (
            "FlowLexicalTests",
            include_str!("../tests/FlowLexicalTests.lean"),
        ),
        (
            "FlowFunctionDataTests",
            include_str!("../tests/FlowFunctionDataTests.lean"),
        ),
        (
            "FlowDeleteTests",
            include_str!("../tests/FlowDeleteTests.lean"),
        ),
        (
            "FlowOrdinaryTests",
            include_str!("../tests/FlowOrdinaryTests.lean"),
        ),
        (
            "FlowForwardTests",
            include_str!("../tests/FlowForwardTests.lean"),
        ),
        (
            "FlowBoundTests",
            include_str!("../tests/FlowBoundTests.lean"),
        ),
        (
            "FlowConstructTests",
            include_str!("../tests/FlowConstructTests.lean"),
        ),
        (
            "FlowSuperTests",
            include_str!("../tests/FlowSuperTests.lean"),
        ),
        (
            "FlowHeritageTests",
            include_str!("../tests/FlowHeritageTests.lean"),
        ),
        (
            "FlowHeritageBindingTests",
            include_str!("../tests/FlowHeritageBindingTests.lean"),
        ),
        (
            "FlowHeritageParentTests",
            include_str!("../tests/FlowHeritageParentTests.lean"),
        ),
        (
            "FlowPrivateTests",
            include_str!("../tests/FlowPrivateTests.lean"),
        ),
        (
            "FlowPrivateInstallTests",
            include_str!("../tests/FlowPrivateInstallTests.lean"),
        ),
        (
            "FlowProxyTests",
            include_str!("../tests/FlowProxyTests.lean"),
        ),
        (
            "FlowProxyWriteTests",
            include_str!("../tests/FlowProxyWriteTests.lean"),
        ),
        (
            "FlowProxyAssignTests",
            include_str!("../tests/FlowProxyAssignTests.lean"),
        ),
        (
            "FlowProxyKeyTests",
            include_str!("../tests/FlowProxyKeyTests.lean"),
        ),
        (
            "FlowProxyProtoTests",
            include_str!("../tests/FlowProxyProtoTests.lean"),
        ),
        (
            "FlowProxyCallTests",
            include_str!("../tests/FlowProxyCallTests.lean"),
        ),
        (
            "FlowProxyConstructTests",
            include_str!("../tests/FlowProxyConstructTests.lean"),
        ),
        (
            "FlowProxyBindTests",
            include_str!("../tests/FlowProxyBindTests.lean"),
        ),
        (
            "FlowProxyParentTests",
            include_str!("../tests/FlowProxyParentTests.lean"),
        ),
        (
            "FlowProxyParentWriteTests",
            include_str!("../tests/FlowProxyParentWriteTests.lean"),
        ),
        (
            "FlowProxyParentClassTests",
            include_str!("../tests/FlowProxyParentClassTests.lean"),
        ),
        (
            "FlowInstanceTests",
            include_str!("../tests/FlowInstanceTests.lean"),
        ),
        (
            "FlowInstanceTrapTests",
            include_str!("../tests/FlowInstanceTrapTests.lean"),
        ),
        (
            "FlowNativeErrorTests",
            include_str!("../tests/FlowNativeErrorTests.lean"),
        ),
        (
            "FlowErrorCreationTests",
            include_str!("../tests/FlowErrorCreationTests.lean"),
        ),
        (
            "FlowErrorSurfaceTests",
            include_str!("../tests/FlowErrorSurfaceTests.lean"),
        ),
        (
            "FlowCoercionTests",
            include_str!("../tests/FlowCoercionTests.lean"),
        ),
        (
            "FlowObjectTagTests",
            include_str!("../tests/FlowObjectTagTests.lean"),
        ),
        (
            "FlowCoercionMathTests",
            include_str!("../tests/FlowCoercionMathTests.lean"),
        ),
        (
            "FlowCoercionKeyTests",
            include_str!("../tests/FlowCoercionKeyTests.lean"),
        ),
        (
            "FlowNumeralTests",
            include_str!("../tests/FlowNumeralTests.lean"),
        ),
        (
            "FlowNumeralBadTests",
            include_str!("../tests/FlowNumeralBadTests.lean"),
        ),
        ("FlowPlusTests", include_str!("../tests/FlowPlusTests.lean")),
        (
            "FlowLooseTests",
            include_str!("../tests/FlowLooseTests.lean"),
        ),
        (
            "FlowEqualityHookTests",
            include_str!("../tests/FlowEqualityHookTests.lean"),
        ),
        (
            "FlowConversionTests",
            include_str!("../tests/FlowConversionTests.lean"),
        ),
        (
            "FlowConversionHookTests",
            include_str!("../tests/FlowConversionHookTests.lean"),
        ),
        (
            "FlowCommaTests",
            include_str!("../tests/FlowCommaTests.lean"),
        ),
        (
            "FlowCommaEffectTests",
            include_str!("../tests/FlowCommaEffectTests.lean"),
        ),
        (
            "FlowGlobalValueTests",
            include_str!("../tests/FlowGlobalValueTests.lean"),
        ),
        (
            "FlowGlobalShadowTests",
            include_str!("../tests/FlowGlobalShadowTests.lean"),
        ),
        (
            "FlowChainTests",
            include_str!("../tests/FlowChainTests.lean"),
        ),
        (
            "FlowChainCallTests",
            include_str!("../tests/FlowChainCallTests.lean"),
        ),
        (
            "FlowChainDeleteTests",
            include_str!("../tests/FlowChainDeleteTests.lean"),
        ),
        (
            "FlowPowerTests",
            include_str!("../tests/FlowPowerTests.lean"),
        ),
        (
            "FlowPowerEffectsTests",
            include_str!("../tests/FlowPowerEffectsTests.lean"),
        ),
        (
            "FlowPowerSyntaxTests",
            include_str!("../tests/FlowPowerSyntaxTests.lean"),
        ),
        ("FlowBitTests", include_str!("../tests/FlowBitTests.lean")),
        (
            "FlowBitEffectsTests",
            include_str!("../tests/FlowBitEffectsTests.lean"),
        ),
        (
            "FlowBitSyntaxTests",
            include_str!("../tests/FlowBitSyntaxTests.lean"),
        ),
        (
            "FlowDescriptorTests",
            include_str!("../tests/FlowDescriptorTests.lean"),
        ),
        (
            "FlowObjectTests",
            include_str!("../tests/FlowObjectTests.lean"),
        ),
        (
            "FlowPartialTests",
            include_str!("../tests/FlowPartialTests.lean"),
        ),
        (
            "FlowPolicyTests",
            include_str!("../tests/FlowPolicyTests.lean"),
        ),
        (
            "FlowExecutionTests",
            include_str!("../tests/FlowExecutionTests.lean"),
        ),
    ];
    let workers = if std::env::var("JS_PROOF_PARALLEL").as_deref() == Ok("1") {
        HOSTED_FIXTURE_WORKERS
    } else {
        1
    };
    let start = Instant::now();
    each_fixture(&fixtures, workers, |&(name, code)| {
        let begin = Instant::now();
        let input = Snapshot {
            module: "test.mjs".into(),
            source: String::new(),
            spec: String::new(),
            paths: None,
        };
        let job = build.job(&input)?;
        let file = format!("./{name}.lean");
        fs::write(job.path().join(&file), code)?;
        let output = build.lean(job.path(), name, &[&file])?;
        lean::audit(&output, &gates(code)?)?;
        println!("Flow fixture {name} {} ms", begin.elapsed().as_millis());
        Ok(())
    })?;
    println!(
        "Flow fixtures {} in {} ms, model {} ms, workers {workers}",
        fixtures.len(),
        start.elapsed().as_millis(),
        build.cold_ms
    );

    let identity = include_str!("../examples/flow/identity.mjs");
    let quotient = include_str!("../examples/flow/quotient.mjs");
    let job_for = |source: &str| {
        build.job(&Snapshot {
            module: "entry.mjs".into(),
            source: source.into(),
            spec: String::new(),
            paths: None,
        })
    };
    let setup = |source: &str| -> Result<_> {
        let job = job_for(source)?;
        compile(&build, job.path(), "FlowInput", INPUT)?;
        Ok(job)
    };
    let id = include_str!("../examples/flow/Identity.lean");
    let good = setup(identity)?;
    let audit = check(&build, good.path(), id)?;
    assert_eq!(audit.len(), GOALS.len());

    // A rejected file cannot acquire the previous or next file's proof.
    let (timeout, pairs) = batch_requests(args(&[
        "examples/flow/identity.mjs",
        "--trusted-proof",
        "examples/flow/Identity.lean",
        "examples/flow/replace.mjs",
        "--trusted-proof",
        "examples/flow/Identity.lean",
        "examples/flow/identity.mjs",
        "--trusted-proof",
        "examples/flow/Identity.lean",
        "--timeout-ms",
        "90000",
        "--json",
    ]))?;
    let report = batch(&build, Instant::now(), timeout, &pairs);
    assert_eq!(report.code, 2);
    assert_eq!(report.json["ok"], false);
    assert_eq!(
        report.json["summary"],
        json!({"total":3,"proved":2,"unknown":1})
    );
    assert_eq!(report.json["cases"][0]["status"], "proved");
    assert_eq!(report.json["cases"][1]["status"], "unknown");
    assert_eq!(report.json["cases"][1]["proofAudit"], json!({}));
    assert_eq!(report.json["cases"][2]["status"], "proved");
    let replace = setup(include_str!("../examples/flow/replace.mjs"))?;
    check(
        &build,
        replace.path(),
        include_str!("../examples/flow/Replace.lean"),
    )?;
    let draft = setup(quotient)?;
    fs::write(draft.path().join("FlowInit.lean"), INIT)?;
    let init = build.lean(draft.path(), "FlowInit", &["--run", "./FlowInit.lean"])?;
    for name in ["quotient", "apply", "safe", "fromUnknown"] {
        assert_eq!(init.matches(&format!("name := \"{name}\"")).count(), 1);
    }
    assert_eq!(init.matches("Contract.live").count(), 4);
    assert!(init.contains("apply Conditions.verified.mp"));
    assert_eq!(init.matches("intro heap receiver args pre").count(), 4);
    assert!(check(&build, draft.path(), &init).is_err());

    // The caller reuses a helper's contract. Dropping its allocation or
    // suppressing the last throw invalidates an otherwise identical file.
    let conditions = include_str!("../examples/flow/conditions.mjs");
    let spec = include_str!("../examples/flow/Conditions.lean");
    for modified in [
        conditions.replace("const side = {};", ""),
        conditions.replace("finally {\n    throw x;", "finally {\n    return x;"),
        conditions.replace("return through(x);", "return x;"),
    ] {
        assert_ne!(modified, conditions);
        let bad = setup(&modified)?;
        assert!(check(&build, bad.path(), spec).is_err());
    }

    // Returning the input directly preserves the value, but loses every
    // recursive request and hence the certified lower bound on depth.
    let recursive = include_str!("../examples/flow/unwind.mjs");
    let precise = include_str!("../examples/flow/Unwind.lean");
    for altered in [
        recursive.replace("1n + unwind(n - 1n)", "n"),
        recursive.replace("n - 1n", "n"),
    ] {
        assert_ne!(altered, recursive);
        let bad = setup(&altered)?;
        assert!(check(&build, bad.path(), precise).is_err());
    }

    // A proof of the same contract for a different file is insufficient.
    let wrong = setup("export function id(x) { return false; }")?;
    assert!(check(&build, wrong.path(), id).is_err());
    let missing = setup("function id(x){return x;}function spare(){return true;}")?;
    assert!(check(&build, missing.path(), id).is_err());
    let changed = quotient.replace("if (x === 0n) { return 0n; }", "");
    assert_ne!(changed, quotient);
    let unsafe_call = setup(&changed)?;
    assert!(
        check(
            &build,
            unsafe_call.path(),
            include_str!("../examples/flow/Quotient.lean")
        )
        .is_err()
    );

    let wrong_type = quotient.replace("typeof x !== \"bigint\"", "typeof x === \"bigint\"");
    assert_ne!(wrong_type, quotient);
    let reversed = setup(&wrong_type)?;
    assert!(
        check(
            &build,
            reversed.path(),
            include_str!("../examples/flow/Quotient.lean")
        )
        .is_err()
    );

    // Changing only an imported body keeps the entry module unchanged.
    // A changed graph must still invalidate the old behavior proof.
    let mut graph = request(
        "check",
        args(&[
            "examples/flow/linked.mjs",
            "--with",
            "examples/flow/ratio.mjs",
            "--with",
            "examples/flow/invoke.mjs",
            "--trusted-proof",
            "examples/flow/Linked.lean",
        ]),
    )?;
    let original = one(&build, &graph)?;
    assert_eq!(original["goal"], GRAPH_GOAL);
    assert_eq!(original["terminationProved"], true);
    assert_eq!(original["prefixSafetyProved"], true);
    assert_eq!(original["sources"].as_array().unwrap().len(), 3);
    let ratio = &mut graph.dependencies[0].source;
    *ratio = ratio.replace("120n", "121n");
    assert!(one(&build, &graph).is_err());
    graph.dependencies[0].source = "function quotient(x){return x;}".to_owned();
    assert!(one(&build, &graph).is_err());
    graph.dependencies.pop();
    assert!(one(&build, &graph).is_err());

    // The check goal is generated independently. Arbitrary new axioms
    // can typecheck Lean source but the separate final audit rejects them.
    let axiom = setup(identity)?;
    let unchecked = "import FlowInput\nnamespace UserProof\nopen JsProof.Flow\ndef contracts : Contracts := []\naxiom checked : Verified FlowInput.program contracts\nend UserProof\n";
    assert_eq!(
        check(&build, axiom.path(), unchecked).unwrap_err().code,
        "audit"
    );
    assert!(setup("export function bad(x) { return undeclared(x); }").is_err());
    check_partial(&build)?;
    check_diagnostic_readers(&build)?;
    check_refutations(&build)?;
    check_inference(&mut build)
}
