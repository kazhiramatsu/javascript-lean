use super::*;

fn examples() -> Vec<String> {
    ["entry.js", "store.js", "public.mjs"]
        .map(|f| format!("examples/esm/live/{f}"))
        .to_vec()
}

fn fixture() -> Result<Bundle> {
    Ok(Bundle::new(
        load(&examples())?,
        Evidence {
            evaluation_order: ["./store.js", "./public.mjs", "./entry.js"]
                .map(String::from)
                .to_vec(),
            assertions: 8,
        },
    ))
}

#[test]
fn closed_input_and_order() -> Result<()> {
    let sample = fixture()?;
    let mut paths = examples();
    paths.swap(1, 2);
    assert_eq!(load(&paths)?, sample.files);
    assert_eq!(
        sample.evidence.positions(&sample.files)?,
        r#"include_str "m2.name", include_str "m1.name", include_str "m0.name""#
    );
    paths.push(paths[0].clone());
    assert_eq!(load(&paths).unwrap_err().code, "invalid-graph");
    for invalid in [
        "",
        "a.cjs",
        "graph.CJS",
        "3.js",
        "../a.js",
        "parent/b.mjs",
        ".js",
        "a.js\n",
        "x\".js",
    ] {
        assert!(basename(invalid).is_err(), "{invalid:?}");
    }
    let dir = tempfile::tempdir()?;
    let other = dir.path().join("another.mjs");
    fs::write(&other, "export {};")?;
    assert_eq!(
        load(&[examples()[0].clone(), other.display().to_string()])
            .unwrap_err()
            .code,
        "invalid-graph"
    );
    let mut bundle = fixture()?;
    bundle.evidence.evaluation_order[2] = "./store.js".into();
    assert_eq!(
        bundle.evidence.positions(&bundle.files).unwrap_err().code,
        "invalid-graph"
    );
    bundle.evidence.evaluation_order[2] = "./entry.js".into();
    bundle.evidence.evaluation_order[1] = "./absent.js".into();
    assert_eq!(
        bundle.evidence.positions(&bundle.files).unwrap_err().code,
        "invalid-graph"
    );
    Ok(())
}

#[test]
fn untrusted_bundles_are_data_only() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let path = dir.join("graph.json");
    let mut bundle = fixture()?;
    let original = bundle.encoded()?;
    fs::write(&path, &original)?;
    assert_eq!(Bundle::read(dir, Some(&examples()))?.encoded()?, original);
    let mut reversed = examples();
    reversed.swap(0, 1);
    assert_eq!(
        Bundle::read(dir, Some(&reversed)).unwrap_err().code,
        "input-mismatch"
    );
    bundle.files[1].source.push('\n');
    fs::write(&path, bundle.encoded()?)?;
    assert_eq!(Bundle::read(dir, None).unwrap_err().code, "invalid-graph");
    bundle.files[1].sha256 = sha256(&bundle.files[1].source);
    fs::write(&path, bundle.encoded()?)?;
    assert_eq!(
        Bundle::read(dir, Some(&examples())).unwrap_err().code,
        "input-mismatch"
    );
    bundle.model_sha256 = "wrong model".into();
    fs::write(&path, bundle.encoded()?)?;
    assert_eq!(Bundle::read(dir, None).unwrap_err().code, "invalid-bundle");
    fs::write(&path, original.replacen('{', r#"{"verdict":true,"#, 1))?;
    assert!(Bundle::read(dir, None).is_err());
    fs::write(&path, &original)?;
    fs::write(dir.join("Check.lean"), "")?;
    assert_eq!(Bundle::read(dir, None).unwrap_err().code, "invalid-bundle");
    Ok(())
}

#[test]
fn source_terms_never_interpolate_javascript_or_filenames() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let mut bundle = fixture()?;
    bundle.files[0].source = "// #eval IO.println \"marker\"\r\nexport {};\n".into();
    let generated = prepare(dir.path(), &bundle.files)?;
    assert!(!generated.contains("marker"));
    assert!(!generated.contains("entry.js"));
    assert_eq!(
        fs::read_to_string(dir.path().join("m0.raw"))?,
        bundle.files[0].source
    );
    assert_eq!(
        fs::read_to_string(dir.path().join("m0.name"))?,
        "./entry.js"
    );
    Ok(())
}

#[test]
fn kernel_checks_inputs_results_and_order() -> Result<()> {
    let build = build(Duration::from_secs(90))?;
    let temp = tempfile::tempdir()?;
    let dest = temp.path().join("proof");
    let mut bundle = propose(&build, load(&examples())?)?;
    assert_eq!(
        bundle.evidence.evaluation_order,
        fixture()?.evidence.evaluation_order
    );
    assert_eq!(bundle.evidence.assertions, 8);
    let first = verified(&build, &bundle, "verify", Some(&dest))?;
    let reloaded = Bundle::read(&dest, Some(&examples()))?;
    let replay = verified(&build, &reloaded, "replay", None)?;
    assert_eq!(
        first.json["proofAudit"],
        json!({"ClosedGraph.checked":["propext"]})
    );
    assert_eq!(
        first.json["certificateSha256"],
        replay.json["certificateSha256"]
    );
    assert_eq!(
        first.json["evaluationOrder"],
        replay.json["evaluationOrder"]
    );
    assert_eq!(first.json["inputs"], replay.json["inputs"]);

    // Both proposals have a complete permutation, end at the root and
    // satisfy the Rust shape checks. Only one has the proven order.
    bundle.evidence.evaluation_order.swap(0, 1);
    bundle.evidence.positions(&bundle.files)?;
    assert!(prove(&build, &bundle).is_err());
    bundle.evidence.evaluation_order.swap(0, 1);
    bundle.evidence.assertions += 1;
    assert!(prove(&build, &bundle).is_err());
    bundle.evidence.assertions -= 1;
    let store = bundle
        .files
        .iter_mut()
        .find(|x| x.name == "./store.js")
        .unwrap();
    store.source = store.source.replace("balance = 2", "balance = 9");
    store.sha256 = sha256(&store.source);
    validate(&bundle.files)?;
    assert!(prove(&build, &bundle).is_err());
    assert_eq!(
        propose(&build, bundle.files).unwrap_err().code,
        "not-proved"
    );
    let root = load(&examples()[..1])?;
    assert_eq!(propose(&build, root).unwrap_err().code, "not-proved");
    Ok(())
}
