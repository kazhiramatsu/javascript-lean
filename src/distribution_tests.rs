use super::*;

fn example(path: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/npm")
        .join(path)
        .display()
        .to_string()
}

fn emitted() -> [String; 2] {
    [
        example("emitted/ratio.mjs"),
        example("emitted/ratio.contract.json"),
    ]
}

#[test]
fn package_input_profiles_are_disjoint() -> Result<()> {
    let artifact = Format::Artifact;
    let package = Format::Package;
    let root = [example("guarded")];
    let (graph, manifest) = package.load(&root)?;
    assert_eq!(graph.len(), 3);
    assert_eq!(
        package.encode(&graph, manifest.as_deref())?.1,
        vec![
            (".".into(), "index.js".into()),
            ("./share".into(), "src/share.mjs".into())
        ]
    );
    assert!(package.encode(&graph, None).is_err());
    assert!(artifact.encode(&graph, None).is_err());
    assert!(Format::Linked.encode(&graph, manifest.as_deref()).is_err());
    assert!(package.load(&emitted()).is_err());
    assert!(artifact.load(&root).is_err());
    let (output, none) = artifact.load(&emitted())?;
    assert!(none.is_none());
    assert_ne!(artifact.encode(&output, None)?.0, graph_json(&output)?);
    assert_ne!(artifact.model_id(), package.model_id());
    Ok(())
}

// Share compiled, audited imports. Every proposal and replay still uses
// a newly created directory and carries its own source and evidence.
#[test]
fn package_and_emitted_artifact_are_checked_by_the_kernel() -> Result<()> {
    let root = tempfile::tempdir()?;
    let artifact = Format::Artifact;
    let package = Format::Package;
    let build = package.build(Duration::from_secs(90))?;
    let (graph, _) = artifact.load(&emitted())?;
    let cert = propose_for(&build, artifact, graph.clone(), None, 128)?;
    let path = root.path().join("emitted");
    let report = verified(&build, &cert, Mode::Verify(Some(&path)))?;
    assert_eq!(report.code, 0);
    assert_eq!(
        report.json["coverage"],
        json!({
            "modules":1,"functions":3,"publicNames":2,"publicFunctions":1,"resolvedImports":0
        })
    );
    assert_eq!(report.json["entryPoints"], json!(["ratio.mjs::split2"]));
    assert_eq!(report.json["publicApi"][0]["name"], "default");
    assert_eq!(report.json["publicApi"][1]["name"], "ratio");
    assert_eq!(
        report.json["declarations"][0]["offset"],
        graph[0].1.find("function").unwrap()
    );
    let saved = Bundle::read_as(artifact, &path, Some(&emitted()))?;
    assert!(Bundle::read_as(package, &path, None).is_err());
    let replay = verified(&build, &saved, Mode::Replay { compare: true })?;
    assert_eq!(
        replay.json["certificateSha256"],
        report.json["certificateSha256"]
    );

    let mut bad = graph.clone();
    bad[0].1 = bad[0].1.replace("x && split(x)", "split(x)");
    let failed = propose_for(&build, artifact, bad.clone(), None, 128)?;
    let detail = verified(&build, &failed, Mode::Verify(None))?;
    assert_eq!(detail.code, 1);
    assert_eq!(detail.json["violation"]["function"], "ratio.mjs::perShare");
    assert_eq!(detail.json["violation"]["target"], "ratio.mjs::split");
    assert_eq!(detail.json["violation"]["actual"], json!(["0n"]));
    assert_eq!(detail.json["violationFromEntry"], false);
    let violation = &detail.json["diagnostics"][0];
    assert_eq!(violation["caller"], "ratio.mjs::perShare");
    assert_eq!(violation["primary"]["line"], 8);
    assert_eq!(violation["primary"]["column"], 10);
    assert_eq!(violation["primary"]["underline"], "         ~~~~~~~~");
    assert_eq!(violation["related"]["line"], 9);
    // Recompute all checksums for the altered file but keep the original proof.
    let forged = Bundle::create(artifact, bad, None, cert.budget, cert.evidence)?;
    assert!(verified(&build, &forged, Mode::Verify(None)).is_err());

    for (old, new) in [
        ("split2 as ratio", "missing as ratio"),
        ("split2 as ratio", "split2 as default"),
        ("split2 as ratio", "split as ratio"),
        (
            "function split(x)",
            "import { fn } from './external.js'; function split(x)",
        ),
        ("function split(x)", "effect(); function split(x)"),
        ("return 42n", "return\n42n"),
        (
            "// examples/npm/guarded/index.js",
            "// before\u{2028}effect();",
        ),
        (
            "split2 as ratio",
            "split2 as ratio }; extra(); export { split2 as other",
        ),
        ("return perShare(x);", "return unknown(x);"),
    ] {
        let mut changed = graph.clone();
        changed[0].1 = changed[0].1.replace(old, new);
        assert_ne!(changed, graph);
        assert!(
            propose_for(&build, artifact, changed, None, 128).is_err(),
            "{new}"
        );
    }
    let mut missing = graph.clone();
    let mut spec: Value = serde_json::from_str(&missing[0].2)?;
    spec["functions"].as_array_mut().unwrap().remove(0);
    missing[0].2 = spec.to_string();
    assert!(propose_for(&build, artifact, missing, None, 128).is_err());

    let (compiled, _) = artifact.load(&[
        example("emitted/share.mjs"),
        example("emitted/share.contract.json"),
    ])?;
    let typescript = propose_for(&build, artifact, compiled.clone(), None, 128)?;
    let ts = verified(&build, &typescript, Mode::Verify(None))?;
    assert_eq!(ts.code, 0);
    assert_eq!(ts.json["publicApi"][0]["target"], "share.mjs::share");
    assert_eq!(ts.json["coverage"]["functions"], 2);
    for (old, new) in [
        ("(x) => 42n", "(x)\r\n=> 42n"),
        ("(x) => x &&", "(x) => {return\nx &&"),
        ("=> 42n / x;", "=> 42n / x; effect();"),
        ("var divide", "let divide"),
        ("var share", "var divide"),
    ] {
        let mut changed = compiled.clone();
        changed[0].1 = changed[0].1.replace(old, new);
        assert_ne!(changed, compiled);
        assert!(
            propose_for(&build, artifact, changed, None, 128).is_err(),
            "{new}"
        );
    }

    let paths = [example("guarded")];
    let (files, manifest) = package.load(&paths)?;
    let package_cert = propose_for(&build, package, files.clone(), manifest.clone(), 128)?;
    let folder = root.path().join("tree");
    let success = verified(&build, &package_cert, Mode::Verify(Some(&folder)))?;
    assert_eq!(success.code, 0);
    assert_eq!(
        success.json["coverage"],
        json!({
            "modules":3,"functions":3,"publicNames":3,"publicFunctions":2,"resolvedImports":2
        })
    );
    assert_eq!(success.json["publicApi"][2]["subpath"], "./share");
    assert_eq!(
        success.json["publicApi"][2]["target"],
        "src/share.mjs::perShare"
    );
    let replay = Bundle::read_as(package, &folder, Some(&paths))?;
    assert_eq!(
        verified(&build, &replay, Mode::Replay { compare: true })?.code,
        0
    );

    // Whitespace belongs to the manifest identity even if it changes no route.
    let edited = format!("{}\n", manifest.as_deref().unwrap());
    let altered = Bundle::create(
        package,
        files.clone(),
        Some(edited),
        replay.budget,
        replay.evidence,
    )?;
    fs::write(folder.join(package.bundle_name()), altered.encoded()?)?;
    assert_eq!(
        Bundle::read_as(package, &folder, Some(&paths))
            .unwrap_err()
            .code,
        "input-mismatch"
    );
    let mut extra = files.clone();
    let unit = &graph[0];
    extra.push((
        "unused.mjs".into(),
        unit.1.clone(),
        unit.2.replace("ratio.mjs", "unused.mjs"),
    ));
    extra.sort();
    assert_eq!(
        propose_for(&build, package, extra, manifest.clone(), 128)
            .unwrap_err()
            .code,
        "unused-module"
    );
    let mut changed = files.clone();
    changed[0].1 = changed[0].1.replace("./src/share.mjs", "./src/absent.mjs");
    assert_eq!(
        propose_for(&build, package, changed, manifest.clone(), 128)
            .unwrap_err()
            .code,
        "missing-module"
    );
    let mut unguarded = files.clone();
    let share = unguarded
        .iter_mut()
        .find(|f| f.0 == "src/share.mjs")
        .unwrap();
    share.1 = share.1.replace("x && divide(x)", "divide(x)");
    let failing = propose_for(&build, package, unguarded, manifest.clone(), 128)?;
    let cross = verified(&build, &failing, Mode::Verify(None))?;
    assert_eq!(cross.code, 1);
    let issue = &cross.json["diagnostics"][0];
    assert_eq!(issue["target"], "internal/math.mjs::split");
    assert_eq!(issue["caller"], "src/share.mjs::perShare");
    assert_eq!(issue["spelling"], "divide");
    assert_eq!(
        issue["stack"],
        json!(["index.js::split", "src/share.mjs::perShare"])
    );
    let from = &issue["callers"][0];
    assert_eq!(from["caller"], "index.js::split");
    assert_eq!(from["target"], "src/share.mjs::perShare");
    assert_eq!(from["location"]["module"], "index.js");
    assert_eq!(from["location"]["sourceLine"], "  return perShare(x);");
    assert_eq!(from["location"]["underline"], "         ~~~~~~~~~~~");
    assert_eq!(issue["primary"]["module"], "src/share.mjs");
    assert_eq!(issue["primary"]["sourceLine"], "  return divide(x);");
    assert_eq!(issue["primary"]["underline"], "         ~~~~~~~~~");
    assert_eq!(issue["related"]["module"], "internal/math.mjs");
    let mut hidden = files;
    hidden[0].1 = hidden[0].1.replace("perShare }", "other as perShare }");
    assert_eq!(
        propose_for(&build, package, hidden, manifest, 128)
            .unwrap_err()
            .code,
        "missing-export"
    );
    paired(build, package_cert, root.path())
}

fn paired(mut build: Build, mut cert: Bundle, base: &Path) -> Result<()> {
    let package = Format::Package;
    let output = example("emitted/ratio.mjs");
    let load = |file: String| emission::Output::take(package, &mut vec!["--emitted".into(), file]);
    cert.attach(load(output.clone())?)?;
    cert.prepare(&mut build)?;
    let proof = base.join("paired");
    let report = verified(&build, &cert, Mode::Verify(Some(&proof)))?;
    assert_eq!(report.code, 0);
    let comparison = &report.json["emitted"];
    assert_eq!(comparison["module"], "ratio.mjs");
    assert_eq!(comparison["equivalent"], true);
    assert_eq!(comparison["contractsProved"], true);
    assert_eq!(comparison["omitted"], json!([]));
    let rows = comparison["bindings"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    assert!(rows.contains(&json!(["index.js::split", "ratio.mjs::split2"])));
    assert!(rows.contains(&json!(["internal/math.mjs::split", "ratio.mjs::split"])));
    let saved = Bundle::read_as(package, &proof, Some(&[example("guarded")]))?;
    saved.compare_current(load(output.clone())?, true)?;
    saved.compare_current(None, false)?;
    assert!(saved.compare_current(None, true).is_err());
    assert!(saved.compare_current(load(output.clone())?, false).is_err());
    assert_eq!(
        verified(&build, &saved, Mode::Replay { compare: true })?.json["emitted"],
        *comparison
    );
    pruned(&build, &mut cert, base)?;
    let renamed = example("emitted/ratio-renamed.mjs");
    cert.attach(load(renamed.clone())?)?;
    let renamed_proof = base.join("paired-renamed");
    let short = verified(&build, &cert, Mode::Verify(Some(&renamed_proof)))?;
    assert_eq!(short.code, 0);
    assert_eq!(short.json["emitted"]["equivalent"], true);
    assert!(
        short.json["emitted"]["bindings"]
            .as_array()
            .unwrap()
            .contains(&json!(["internal/math.mjs::split", "ratio-renamed.mjs::t"]))
    );
    let saved_renamed = Bundle::read_as(package, &renamed_proof, Some(&[example("guarded")]))?;
    saved_renamed.compare_current(load(renamed)?, true)?;
    assert_eq!(
        verified(&build, &saved_renamed, Mode::Replay { compare: true })?.json["emitted"],
        short.json["emitted"]
    );
    let raw = inputs::read(Path::new(&output))?;
    let modified = base.join("ratio.mjs");
    for (old, new) in [
        ("42n", "41n"),
        ("x && split(x)", "split(x)"),
        ("as ratio", "as renamed"),
        ("as ratio", "as ratio, split2 as extra"),
        ("return perShare(x);", "return split(x);"),
        ("function split2(x)", "effect(); function split2(x)"),
    ] {
        let text = raw.replace(old, new);
        assert_ne!(text, raw);
        fs::write(&modified, &text)?;
        let edited = load(modified.display().to_string())?;
        assert!(saved.compare_current(edited.clone(), true).is_err());
        // Use fresh digests. A valid proof of the original package is
        // insufficient to authorize a changed operation or public API.
        cert.attach(edited)?;
        let dir = base.join("rejected");
        let Err(problem) = verified(&build, &cert, Mode::Verify(Some(&dir))) else {
            panic!("accepted changed output: {new}");
        };
        if new == "41n" {
            assert_eq!(problem.code, "program-mismatch");
            let mark = problem.location.unwrap();
            let original = problem.related.unwrap();
            assert_eq!(mark.origin, "emitted");
            assert_eq!(&text[mark.offset..mark.end_offset], "41n / x");
            assert_eq!(original.file, "internal/math.mjs");
            let source = inputs::read(Path::new(&example("guarded/internal/math.mjs")))?;
            assert_eq!(&source[original.offset..original.end_offset], "42n / x");
        }
        assert!(!dir.exists());
    }
    let route = emission::Output::take(
        package,
        &mut vec![
            "--emitted".into(),
            output.clone(),
            "--subpath".into(),
            "./share".into(),
        ],
    )?;
    cert.attach(route)?;
    assert!(verified(&build, &cert, Mode::Verify(None)).is_err());
    let absent = emission::Output::take(
        package,
        &mut vec![
            "--emitted".into(),
            output,
            "--subpath".into(),
            "./absent".into(),
        ],
    )?;
    assert_eq!(cert.attach(absent).unwrap_err().code, "invalid-export");
    arithmetic(&build)
}

fn pruned(build: &Build, cert: &mut Bundle, base: &Path) -> Result<()> {
    let package = Format::Package;
    let input = example("emitted/per-share.mjs");
    let output = |path: &str| {
        emission::Output::take(
            package,
            &mut vec![
                "--emitted".into(),
                path.into(),
                "--subpath".into(),
                "./share".into(),
            ],
        )
    };
    cert.attach(output(&input)?)?;
    let proof = base.join("subpath");
    let report = verified(build, cert, Mode::Verify(Some(&proof)))?;
    assert_eq!(report.code, 0);
    // The original proof still covers the exported wrapper at the root.
    assert_eq!(report.json["coverage"]["functions"], 3);
    let compared = &report.json["emitted"];
    assert_eq!(compared["subpath"], "./share");
    assert_eq!(compared["omitted"], json!(["index.js::split"]));
    assert_eq!(compared["bindings"].as_array().unwrap().len(), 2);
    assert_eq!(compared["contractsProved"], true);
    let saved = Bundle::read_as(package, &proof, Some(&[example("guarded")]))?;
    saved.compare_current(output(&input)?, true)?;
    let replay = verified(build, &saved, Mode::Replay { compare: true })?;
    assert_eq!(replay.json["emitted"], *compared);
    // An unrelated public wrapper may disappear from this subpath, but
    // removing its reachable division makes the alignment fail.
    let broken = base.join("pruned.mjs");
    let text = "export function perShare(r) { return r; }";
    fs::write(&broken, text)?;
    let changed = output(&broken.display().to_string())?;
    assert!(saved.compare_current(changed.clone(), true).is_err());
    cert.attach(changed)?;
    let rejected = base.join("pruned-rejected");
    let Err(problem) = verified(build, cert, Mode::Verify(Some(&rejected))) else {
        panic!("accepted deletion of a required call");
    };
    assert_eq!(problem.code, "call-site-mismatch");
    let mark = problem.location.unwrap();
    assert_eq!(&text[mark.offset..mark.end_offset], "r");
    let original = problem.related.unwrap();
    assert_eq!(original.file, "src/share.mjs");
    let source = inputs::read(Path::new(&example("guarded/src/share.mjs")))?;
    assert_eq!(
        &source[original.offset..original.end_offset],
        "x && divide(x)"
    );
    assert!(!rejected.exists());
    Ok(())
}

fn arithmetic(build: &Build) -> Result<()> {
    let package = Format::Package;
    let (graph, manifest) = package.load(&[example("quote")])?;
    let mut certified = propose_for(build, package, graph.clone(), manifest.clone(), 128)?;
    certified.attach(emission::Output::take(
        package,
        &mut vec!["--emitted".into(), example("emitted/quote.mjs")],
    )?)?;
    let report = verified(build, &certified, Mode::Verify(None))?;
    assert_eq!(report.code, 0);
    assert_eq!(report.json["emitted"]["equivalent"], true);
    // Check code generated by esbuild --minify-identifiers. Both
    // parameters and the intermediate subtotal have changed spelling.
    let minified = example("emitted/quote-renamed.mjs");
    let load = |file: String| emission::Output::take(package, &mut vec!["--emitted".into(), file]);
    certified.attach(load(minified.clone())?)?;
    let renamed = verified(build, &certified, Mode::Verify(None))?;
    assert_eq!(renamed.code, 0);
    assert_eq!(renamed.json["emitted"]["equivalent"], true);
    let raw = inputs::read(Path::new(&minified))?;
    let tmp = tempfile::tempdir()?;
    let artifact = tmp.path().join("quote-renamed.mjs");
    for (old, new) in [
        ("t * o", "o * t"), // equal for BigInts, outside the renaming proof
        ("r(t, o)", "r(t, t)"),
        ("s - 4n", "o - 4n"),
        ("var r = (t, o)", "var r = (t, t)"),
        ("const s = r(t, o);", "const o = r(t, o);"),
        ("var u = (t, o)", "var u = (t, o, u)"),
    ] {
        let changed = raw.replace(old, new);
        assert_ne!(changed, raw);
        fs::write(&artifact, &changed)?;
        certified.attach(load(artifact.display().to_string())?)?;
        let Err(problem) = verified(build, &certified, Mode::Verify(None)) else {
            panic!("invalid binding accepted: {new}")
        };
        if new == "o - 4n" {
            assert_eq!(problem.code, "program-mismatch");
            let emitted = problem.location.unwrap();
            let before = problem.related.unwrap();
            assert_eq!(&changed[emitted.offset..emitted.end_offset], "o");
            assert_eq!(emitted.offset, changed.find("o - 4n").unwrap());
            assert_eq!(before.module, "index.js");
            assert_eq!(&graph[0].1[before.offset..before.end_offset], "gross");
            assert!(problem.message.contains("source gross"));
        }
    }
    let mut invalid = graph.clone();
    invalid[0].2 = invalid[0].2.replace("\"2n\"", "true");
    assert_ne!(invalid, graph);
    assert_eq!(
        propose_for(build, package, invalid, manifest.clone(), 128)
            .unwrap_err()
            .code,
        "invalid-contract"
    );
    let mut changed = graph.clone();
    changed[0].2 = changed[0].2.replace("\"2n\"", "\"3n\"");
    assert_ne!(changed, graph);
    let cert = propose_for(build, package, changed, manifest, 128)?;
    let bad = verified(build, &cert, Mode::Verify(None))?;
    assert_eq!(bad.code, 1);
    assert_eq!(bad.json["claims"][0]["verdict"], "refuted");
    let issue = &bad.json["diagnostics"][0];
    assert_eq!(issue["code"], "postcondition");
    assert_eq!(issue["returnedExpression"], true);
    assert_eq!(issue["primary"]["sourceLine"], "  return gross - 4n + 2n;");
    assert_eq!(
        issue["primary"]["underline"],
        format!("         {}", "~".repeat("gross - 4n + 2n".len()))
    );
    assert_eq!(issue["related"]["line"], 10);
    assert_eq!(issue["inputs"], bad.json["claims"][0]["sample"]);
    let amount = |field: &str| {
        issue[field]["return"]
            .as_str()
            .unwrap()
            .strip_suffix('n')
            .unwrap()
            .parse::<i64>()
            .unwrap()
    };
    assert_eq!(amount("expected") - amount("actual"), 1);
    Ok(())
}
