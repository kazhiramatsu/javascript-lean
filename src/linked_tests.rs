use super::*;

fn propose(build: &Build, graph: Graph, budget: u32) -> Result<Bundle> {
    propose_for(build, Format::Linked, graph, None, budget)
}

fn fixture() -> Graph {
    let contract = |file: &str, name: &str, pre: Value, ret: Value| {
        json!({
            "schema":"js-lean.contract/1", "module":file, "mode":"strict-module",
            "functions":[{"name":name, "args":{"x":"bigint"}, "pre":pre, "post":{"return":ret}}]
        })
        .to_string()
    };
    let nonzero = json!(["ne", "$x", "0n"]);
    let result = json!(["truncDiv", "42n", "$x"]);
    vec![
        (
            "entry.mjs".into(),
            "import { quotient as divide } from './lib.mjs';\r\nexport function guarded(x) { return x && divide(x); }\n".into(),
            contract("entry.mjs", "guarded", json!(true), json!(["if", nonzero, result, "0n"])),
        ),
        (
            "lib.mjs".into(),
            "export function quotient(x) { return 42n / x; }\n".into(),
            contract("lib.mjs", "quotient", nonzero, result),
        ),
    ]
}

fn write_files(root: &Path, graph: &[File]) -> Result<Vec<String>> {
    let mut args = Vec::new();
    for (file, code, contract) in graph {
        let js = root.join(file);
        let spec = root.join(format!("{file}.spec.json"));
        fs::write(&js, code)?;
        fs::write(&spec, contract)?;
        args.push(js.display().to_string());
        args.push(spec.display().to_string());
    }
    Ok(args)
}

// Deliberately synthetic. Storage and the protocol checks do not prove this.
fn violation() -> Evidence {
    Evidence::Violation(Violation {
        function: "entry.mjs::guarded".into(),
        args: vec![json!("0n")],
        bound: 32,
        target: "lib.mjs::quotient".into(),
        actual: vec![json!("0n")],
    })
}

#[test]
fn paired_inputs_preserve_order_and_all_bytes() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let graph = fixture();
    let args = write_files(temp.path(), &graph)?;
    assert_eq!(load(&args)?, graph);
    let dir = job(&graph_json(&graph)?, 121)?;
    let raw = fs::read_to_string(dir.path().join("graph.json"))?;
    assert_eq!(raw, serde_json::to_string(&graph)?);
    assert!(raw.contains(r#";\r\nexport"#));
    assert_eq!(fs::read_to_string(dir.path().join("budget.txt"))?, "121");
    assert_eq!(load(&[]).unwrap_err().code, "usage");
    assert_eq!(load(&args[..3]).unwrap_err().code, "usage");
    assert_eq!(
        load(&[args.clone(), args.clone()].concat())
            .unwrap_err()
            .code,
        "invalid-graph"
    );
    let other = temp.path().join("other");
    fs::create_dir(&other)?;
    let moved = write_files(&other, &graph)?;
    for (i, replacement) in moved.into_iter().enumerate() {
        let mut copy = args.clone();
        copy[i] = replacement;
        assert_eq!(load(&copy).unwrap_err().code, "invalid-graph");
    }
    let mut bad = graph;
    bad[1].0 = "../lib.mjs".into();
    assert!(graph_json(&bad).is_err());
    Ok(())
}

#[cfg(unix)]
#[test]
fn symlinks_do_not_supply_inputs_or_proofs() -> Result<()> {
    use std::os::unix::fs::symlink;
    let temp = tempfile::tempdir()?;
    let files = temp.path().join("files");
    fs::create_dir(&files)?;
    let args = write_files(&files, &fixture())?;
    let alias = temp.path().join("alias");
    symlink(&files, &alias)?;
    let paths = args
        .iter()
        .map(|p| p.replace("/files/", "/alias/"))
        .collect::<Vec<_>>();
    assert_eq!(load(&paths).unwrap_err().code, "unsafe-path");
    for path in &args {
        let original = temp.path().join("original");
        fs::rename(path, &original)?;
        symlink(&original, path)?;
        assert_eq!(load(&args).unwrap_err().code, "unsafe-path");
        fs::remove_file(path)?;
        fs::rename(original, path)?;
    }
    let dir = temp.path().join("proof");
    fs::create_dir(&dir)?;
    symlink(&args[0], dir.join("linked.json"))?;
    assert_eq!(
        Bundle::read_as(Format::Linked, &dir, None)
            .unwrap_err()
            .code,
        "unsafe-path"
    );
    Ok(())
}

#[test]
fn stale_sources_and_noncanonical_bundles_fail_closed() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let bundle = Bundle::create(Format::Linked, fixture(), None, 128, violation())?;
    let mut args = write_files(root, &bundle.graph)?;
    let dir = root.join("proof");
    fs::create_dir(&dir)?;
    let path = dir.join("linked.json");
    let original = bundle.encoded()?;
    fs::write(&path, &original)?;
    for input in &args {
        let text = fs::read_to_string(input)?;
        fs::write(input, format!("{text} "))?;
        assert_eq!(
            Bundle::read_as(Format::Linked, &dir, Some(&args))
                .unwrap_err()
                .code,
            "input-mismatch"
        );
        fs::write(input, text)?;
    }
    assert_eq!(
        Bundle::read_as(Format::Linked, &dir, Some(&args))?.encoded()?,
        original
    );
    assert_eq!(
        Bundle::read_as(Format::Linked, &dir, None)?.encoded()?,
        original
    );
    assert_eq!(
        Bundle::read_as(Format::Linked, &dir, Some(&args[..2]))
            .unwrap_err()
            .code,
        "input-mismatch"
    );
    args.rotate_left(2);
    assert_eq!(
        Bundle::read_as(Format::Linked, &dir, Some(&args))
            .unwrap_err()
            .code,
        "input-mismatch"
    );
    for altered in [
        original.replace(PROFILE, crate::PROFILE),
        original.replace(&bundle.toolchain, "other"),
        original.replace(&bundle.model_sha256, "other"),
        original.replace(&bundle.graph_sha256, "other"),
        original.replace("42n / x", "43n / x"),
        original.replace(&bundle.evidence_sha256, "other"),
        original.replace("\"bound\": 32", "\"bound\": 33"),
        original.trim_end().into(),
        original.replacen('{', r#"{"status":"proved","#, 1),
    ] {
        fs::write(&path, altered)?;
        assert!(Bundle::read_as(Format::Linked, &dir, None).is_err());
    }
    fs::write(&path, original)?;
    fs::write(dir.join("LinkedReplay.lean"), "")?;
    assert_eq!(
        Bundle::read_as(Format::Linked, &dir, None)
            .unwrap_err()
            .code,
        "invalid-bundle"
    );
    Ok(())
}

#[test]
fn untrusted_proposals_and_transcripts() -> Result<()> {
    let graph = fixture();
    let cert = Bundle::create(Format::Linked, graph.clone(), None, 128, violation())?;
    let offset = graph[0].1.find("export").unwrap();
    let data = json!({
        "input":graph_json(&graph)?, "allProved":false, "evidence":cert.evidence,
        "entryPoints":["entry.mjs::guarded"],
        "imports":[{"module":"entry.mjs","local":"divide","target":"lib.mjs::quotient","offset":0}],
        "declarations":[
            {"name":"entry.mjs::guarded", "offset":offset, "exported":true, "params":["x"],
             "domain":["bigint"], "pre":true, "post":{"return":"$x"}},
            {"name":"lib.mjs::quotient", "offset":0,"exported":true,"params":["x"],
             "domain":["bigint"], "pre":["ne","$x","0n"], "post":{"return":"$x"}}
        ]
    });
    let audit = GOALS
        .iter()
        .map(|s| format!("'{s}' depends on axioms: [propext]"))
        .collect::<Vec<_>>()
        .join("\n");
    let transcript = |echo: &Value| format!("{audit}\ndata {echo}\n");
    checked(&cert, &transcript(&data))?;
    for (path, replacement) in [
        ("/allProved", json!(true)),
        ("/input", json!("[]")),
        ("/evidence/violation/args/0", json!("1n")),
        ("/evidence/violation/actual/0", json!("1n")),
        ("/entryPoints/0", json!("lib.mjs::quotient")),
        ("/declarations/0/pre", json!(false)),
        ("/declarations/1/exported", json!(false)),
        ("/imports/0/target", json!("lib.mjs::missing")),
    ] {
        let mut wrong = data.clone();
        *wrong.pointer_mut(path).unwrap() = replacement;
        assert!(checked(&cert, &transcript(&wrong)).is_err(), "{path}");
    }
    for text in [
        transcript(&data).replace("[propext]", "[sorryAx]"),
        transcript(&data).replace("CheckedLinked.boundary", "CheckedLinked.result"),
        transcript(&data).replace("\ndata ", "\nmetadata "),
    ] {
        assert!(checked(&cert, &text).is_err());
    }
    assert!(Bundle::create(Format::Linked, graph.clone(), None, 31, violation()).is_err());
    assert!(
        Bundle::create(
            Format::Linked,
            graph.clone(),
            None,
            MAX_BUDGET + 1,
            violation()
        )
        .is_err()
    );
    assert!(
        Bundle::create(
            Format::Linked,
            graph.clone(),
            None,
            128,
            Evidence::Tickets(vec![])
        )
        .is_err()
    );
    for wrong in [
        json!({"tickets":[{"verdict":"unknown","sample":[],"bound":10,"actual":null}]}),
        json!({"tickets":[{"verdict":"proved","sample":[],"bound":129,"actual":null}]}),
        json!({"tickets":[{"verdict":"refuted","sample":[],"bound":10,"actual":null}]}),
    ] {
        assert!(
            Bundle::create(
                Format::Linked,
                graph.clone(),
                None,
                128,
                serde_json::from_value(wrong)?
            )
            .is_err()
        );
    }
    Ok(())
}

fn check_map_bindings(build: &Build, graph: &[File]) -> Result<()> {
    let change = |body: &str| {
        let mut g = graph.to_vec();
        g[0].1 = g[0].1.replace("return xs.map(guarded);", body);
        assert_ne!(g[0].1, graph[0].1);
        g
    };
    let copied = change("const first = guarded; const f = first; return xs.map(f);");
    let cert = propose(build, copied.clone(), 128)?;
    let report = verified(build, &cert, Mode::Verify(None))?;
    assert_eq!(report.code, 0);
    let mapping = &report.json["mapping"];
    assert_eq!(mapping["callback"], "f");
    assert_eq!(mapping["importBinding"], "guarded");
    assert_eq!(mapping["aliases"][1]["init"], "first");
    let mut forged: Mapping = serde_json::from_value(mapping.clone())?;
    assert!(forged.references(&copied[0].1, 0));
    forged.aliases[0].value_offset += 1;
    assert!(!forged.references(&copied[0].1, 0));

    for body in [
        "const q = later; const later = guarded; return xs.map(q);",
        "const f = f; return xs.map(f);",
        "const f = guarded; const f = guarded; return xs.map(f);",
        "const xs = guarded; return xs.map(guarded);",
        "const guarded = guarded; return xs.map(guarded);",
        "const q = xs; return xs.map(q);",
        "let f = guarded; return xs.map(f);",
        "const f = guarded; f = xs; return xs.map(f);",
    ] {
        assert!(propose(build, change(body), 128).is_err(), "{body}");
    }
    let mut recursive = graph.to_vec();
    recursive[1].1 = format!(
        "import {{ quotients }} from './batch.mjs';\n{}",
        recursive[1].1
    );
    assert_eq!(
        propose(build, recursive, 128).unwrap_err().code,
        "map-reimport"
    );
    let mut wrong_mode = graph.to_vec();
    wrong_mode[0].2 = wrong_mode[0].2.replace("strict-module", "script");
    assert!(propose(build, wrong_mode, 128).is_err());

    let mut flags = graph[..2].to_vec();
    let mut spec: Value = serde_json::from_str(&flags[0].2)?;
    spec["args"]["xs"] = json!("boolean[]");
    spec["post"]["map"] = json!("$element");
    flags[0].2 = spec.to_string();
    flags[1].1 = "export function guarded(flag) { return flag; }".into();
    flags[1].2 = json!({
        "schema":"js-lean.contract/1", "module":"entry.mjs", "mode":"strict-module",
        "functions":[{"name":"guarded","args":{"flag":"boolean"},
                      "pre":true,"post":{"return":"$flag"}}]
    })
    .to_string();
    let cert = propose(build, flags, 128)?;
    let report = verified(build, &cert, Mode::Verify(None))?;
    assert_eq!(report.code, 0);
    assert_eq!(
        report.json["declarations"][0]["domain"],
        json!(["boolean[]"])
    );
    Ok(())
}

// One shared model build, separate search and proof directories for each case.
#[test]
fn guarded_and_unguarded_external_call() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let args = write_files(temp.path(), &fixture())?;
    let build = build(Duration::from_secs(90))?;
    let cert = propose(&build, load(&args)?, 128)?;
    let dir = temp.path().join("proof");
    let report = verified(&build, &cert, Mode::Verify(Some(&dir)))?;
    assert_eq!(report.code, 0, "{}", report.json);
    assert_eq!(report.json["entryPoints"], json!(["entry.mjs::guarded"]));
    assert_eq!(report.json["imports"][0]["local"], "divide");
    assert_eq!(report.json["imports"][0]["target"], "lib.mjs::quotient");
    assert_eq!(report.json["claims"].as_array().unwrap().len(), 2);
    for goal in GOALS {
        assert!(report.json["proofAudit"][*goal].is_array());
    }
    let saved = Bundle::read_as(Format::Linked, &dir, Some(&args))?;
    let replay = verified(&build, &saved, Mode::Replay { compare: true })?;
    assert!(report.same_evidence(&replay));

    let mut eager = fixture();
    eager[0].1 = eager[0].1.replace("x && divide(x)", "divide(x)");
    let cert = propose(&build, eager, 128)?;
    let dir = temp.path().join("violation");
    let failed = verified(&build, &cert, Mode::Verify(Some(&dir)))?;
    assert_eq!(failed.code, 1, "{}", failed.json);
    assert_eq!(failed.json["violation"]["function"], "entry.mjs::guarded");
    assert_eq!(failed.json["violation"]["args"], json!(["0n"]));
    assert_eq!(failed.json["violation"]["target"], "lib.mjs::quotient");
    assert_eq!(failed.json["violation"]["actual"], json!(["0n"]));
    assert_eq!(failed.json["violationFromEntry"], true);
    assert_eq!(failed.json["claims"], json!([]));
    let saved = Bundle::read_as(Format::Linked, &dir, None)?;
    let replay = verified(&build, &saved, Mode::Replay { compare: false })?;
    assert_eq!(replay.json["inputOrigin"], "snapshot");
    assert!(failed.same_evidence(&replay));

    // Even with recomputed digests, the bad-call proof does not transfer
    // to code that skips the call at zero.
    let forged = Bundle::create(Format::Linked, fixture(), None, cert.budget, cert.evidence)?;
    let invalid = temp.path().join("invalid");
    assert!(verified(&build, &forged, Mode::Verify(Some(&invalid))).is_err());
    assert!(!invalid.exists());

    // An ordinary failed postcondition has a checked ticket and no call violation.
    let wrong = vec![(
        "flag.js".into(),
        "export function identity(x) { return x; }".into(),
        json!({"schema":"js-lean.contract/1","module":"flag.js","mode":"strict-module",
            "functions":[{"name":"identity","args":{"x":"boolean"},
                "pre":true,"post":{"return":false}}]})
        .to_string(),
    )];
    let cert = propose(&build, wrong, 128)?;
    let mismatch = verified(&build, &cert, Mode::Verify(None))?;
    assert_eq!(mismatch.code, 1, "{}", mismatch.json);
    assert!(mismatch.json["violation"].is_null());
    assert_eq!(mismatch.json["claims"][0]["verdict"], "refuted");
    assert_eq!(mismatch.json["claims"][0]["sample"], json!([true]));
    assert_eq!(mismatch.json["claims"][0]["actual"], json!({"return":true}));

    // The negative README example's exception matches its postcondition.
    // A failing call precondition is sufficient on its own.
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/esm/contracts");
    let from_examples = |entry: &str| -> Result<Graph> {
        let files = [entry, "math"]
            .into_iter()
            .flat_map(|stem| [format!("{stem}.mjs"), format!("{stem}.spec.json")])
            .map(|file| example.join(file).display().to_string())
            .collect::<Vec<_>>();
        load(&files)
    };
    let positive = propose(&build, from_examples("entry")?, 128)?;
    let checked = verified(&build, &positive, Mode::Verify(None))?;
    assert_eq!(checked.code, 0);
    let negative = propose(&build, from_examples("unsafe")?, 128)?;
    let rejected = verified(&build, &negative, Mode::Verify(None))?;
    assert_eq!(rejected.code, 1);
    assert_eq!(rejected.json["violation"]["args"], json!([]));
    assert_eq!(rejected.json["violation"]["actual"], json!(["0n"]));
    assert_eq!(rejected.json["violation"]["target"], "math.mjs::quotient");

    // A mapped entry represents every dense primitive array, including [].
    let mut graph = from_examples("batch")?;
    graph.insert(1, from_examples("entry")?.remove(0));
    check_map_bindings(&build, &graph)?;
    let array = propose(&build, graph.clone(), 128)?;
    let mapped = temp.path().join("mapped");
    let safe = verified(&build, &array, Mode::Verify(Some(&mapped)))?;
    assert_eq!(safe.code, 0, "{}", safe.json);
    assert_eq!(safe.json["mapping"]["target"], "entry.mjs::guarded");
    assert_eq!(safe.json["declarations"][0]["domain"], json!(["bigint[]"]));
    assert_eq!(safe.json["claims"][0]["sample"], json!([["0n"]]));
    assert_eq!(safe.json["claims"].as_array().unwrap().len(), 3);
    let saved = Bundle::read_as(Format::Linked, &mapped, None)?;
    let replay = verified(&build, &saved, Mode::Replay { compare: false })?;
    assert!(safe.same_evidence(&replay));

    let mut bad_element = graph.clone();
    let mut spec: Value = serde_json::from_str(&bad_element[0].2)?;
    spec["post"]["map"] = json!("1n");
    bad_element[0].2 = spec.to_string();
    let cert = propose(&build, bad_element, 128)?;
    let mismatch = verified(&build, &cert, Mode::Verify(None))?;
    assert_eq!(mismatch.code, 1);
    assert_eq!(mismatch.json["claims"][0]["sample"], json!([["0n"]]));
    assert_eq!(
        mismatch.json["claims"][0]["actual"],
        json!({"return":["0n"]})
    );

    let unsafe_array = propose(&build, from_examples("unsafe-batch")?, 128)?;
    let failed = verified(&build, &unsafe_array, Mode::Verify(None))?;
    assert_eq!(failed.code, 1);
    let diagnostic = &failed.json["diagnostics"][0];
    assert_eq!(diagnostic["callback"], "quotient");
    assert_eq!(diagnostic["primary"]["line"], 4);
    assert_eq!(diagnostic["primary"]["column"], 10);
    assert_eq!(
        diagnostic["primary"]["underline"],
        format!("         {}", "~".repeat("xs.map(quotient)".len()))
    );
    assert_eq!(diagnostic["related"]["module"], "math.mjs");
    assert_eq!(diagnostic["elementIndex"], 0);
    assert_eq!(failed.json["violation"]["index"], 0);
    assert_eq!(failed.json["violation"]["args"], json!([["0n"]]));
    assert_eq!(failed.json["violation"]["actual"], json!(["0n"]));
    assert_eq!(failed.json["violation"]["target"], "math.mjs::quotient");
    assert_eq!(failed.json["violationFromEntry"], true);
    for (part, replacement) in [
        ("return xs", "return\nxs"),
        ("xs.map", "other.map"),
        ("xs.map", "xs.forEach"),
        ("map(guarded)", "map(guarded, xs)"),
        ("map(guarded)", "map(unknown)"),
        ("quotients(xs)", "quotients(guarded)"),
        ("return xs", "xs.map = guarded; return xs"),
        (";\n}", ";\n} extra;"),
    ] {
        let mut changed = graph.clone();
        changed[0].1 = changed[0].1.replace(part, replacement);
        assert_ne!(changed[0].1, graph[0].1);
        assert!(propose(&build, changed, 128).is_err(), "{replacement}");
    }

    for (expr, code) in [
        ("divide", "function-value"),
        ("x && divide", "function-value"),
        ("absent(x)", "unresolved-call"),
        ("divide()", "call-domain"),
        ("guarded(x)", "recursive-call"),
    ] {
        let mut graph = fixture();
        graph[0].1 = graph[0].1.replace("x && divide(x)", expr);
        assert_eq!(
            propose(&build, graph, 128).unwrap_err().code,
            code,
            "{expr}"
        );
    }
    let mut callback = fixture();
    callback[0].1 = callback[0].1.replace("x && divide(x)", "x.map(divide)");
    assert!(propose(&build, callback, 128).is_err());
    let mut missing = fixture();
    missing.pop();
    assert_eq!(
        propose(&build, missing, 128).unwrap_err().code,
        "missing-module"
    );

    let mut private = fixture();
    private[1].1 = private[1].1.replace("export ", "");
    assert_eq!(
        propose(&build, private, 128).unwrap_err().code,
        "private-import"
    );
    let mut open = fixture();
    open.remove(0);
    assert_eq!(
        propose(&build, open, 128).unwrap_err().code,
        "open-precondition"
    );
    Ok(())
}
