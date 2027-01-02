use super::*;

fn examples() -> Vec<String> {
    ["entry.js", "store.js", "public.mjs"]
        .map(|f| format!("examples/esm/live/{f}"))
        .to_vec()
}

fn fixture() -> Result<Bundle> {
    Ok(Bundle::new(
        Profile::Live,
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
    // The earlier model used a const binding for the internal default
    // expression slot. An otherwise well-formed old ID must fail closed.
    let old = "e8122992b6c11d83b76775007a724fcad673aa53fa75ce07581aaf1046df4343";
    bundle.model_sha256 = old.into();
    fs::write(&path, bundle.encoded()?)?;
    assert_eq!(Bundle::read(dir, None).unwrap_err().code, "invalid-bundle");
    // Even a change to the diagnostic fields in the shared Lean syntax
    // changes the pinned model. Never reuse a pre-change receipt.
    bundle.model_sha256 = "d6156a10d2099e887e7af362ef9a5f597fe6318603edb80c570189f2c4ffa944".into();
    fs::write(&path, bundle.encoded()?)?;
    assert_eq!(Bundle::read(dir, None).unwrap_err().code, "invalid-bundle");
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
fn metadata_prefilter_tracks_word_boundaries() {
    for text in [
        "// evaluating",
        "metadata",
        "$eval",
        "eval2",
        "_meta",
        "evaluate()",
    ] {
        assert!(!may_use_metadata(text), "{text}");
    }
    for text in [
        "import.meta",
        "import /* comment */ . meta ;",
        "eval('')",
        "(0, eval)('')",
    ] {
        assert!(may_use_metadata(text), "{text}");
    }
}

fn json_examples() -> Vec<String> {
    ["entry.js", "warm.js", "catalog.json", "cache.mjs"]
        .map(|f| format!("examples/esm/json/{f}"))
        .to_vec()
}

#[test]
fn json_is_a_dependency_only() -> Result<()> {
    assert!(basename("catalog.json").is_ok());
    assert!(!inputs::valid_module("catalog.json"));
    for name in [".json", "0.json", "bad.JSON", "a/b.json", "a\n.json"] {
        assert!(basename(name).is_err(), "{name:?}");
    }
    let mut paths = json_examples();
    let first = load(&paths)?;
    paths[1..].reverse();
    assert_eq!(first, load(&paths)?);
    paths.swap(0, 2);
    assert_eq!(load(&paths).unwrap_err().code, "invalid-graph");
    Ok(())
}

#[test]
fn kernel_checks_shared_json_identity_and_effect_order() -> Result<()> {
    let mut build = build(Duration::from_secs(90))?;
    let mut paths = json_examples();
    let temp = tempfile::tempdir()?;
    let dir = temp.path().join("json");
    let mut bundle = propose(&mut build, load(&paths)?)?;
    assert_eq!(bundle.profile, Profile::Json);
    assert_eq!(bundle.evidence.assertions, 12);
    assert_eq!(
        bundle.evidence.evaluation_order,
        ["./catalog.json", "./warm.js", "./cache.mjs", "./entry.js"]
    );
    let original = verified(&build, &bundle, "verify", Some(&dir))?;
    assert!(
        build
            .gates
            .contains_key("JsProof.Test262.ModuleJSONCli.Claim.executed")
    );
    assert!(!build.gates.contains_key("JsProof.Test262.ModuleMeta.claim"));
    paths[1..].reverse();
    let saved = Bundle::read(&dir, Some(&paths))?;
    let replay = verified(&build, &saved, "replay", None)?;
    assert_eq!(
        original.json["certificateSha256"],
        replay.json["certificateSha256"]
    );
    assert_eq!(
        replay.json["proofAudit"],
        json!({"ClosedGraph.checked":["propext"]})
    );

    // Both schedules end at the entry and mention each input exactly
    // once. Only the first occurrence of each request sets its order.
    bundle.evidence.evaluation_order.swap(1, 2);
    bundle.evidence.positions(&bundle.files)?;
    assert!(prove(&build, &bundle).is_err());
    bundle.evidence.evaluation_order.swap(1, 2);
    bundle.evidence.assertions -= 1;
    assert!(prove(&build, &bundle).is_err());
    bundle.evidence.assertions += 1;
    for (name, from, to) in [
        ("./catalog.json", "-0", "0"),
        ("./catalog.json", "10.5", "10.5,"),
        ("./entry.js", "view.default, catalog", "view, catalog"),
        ("./entry.js", " with { type: \"json\" }", ""),
        ("./entry.js", "type: \"json\"", "type: \"text\""),
    ] {
        let mut changed = load(&paths)?;
        let file = changed.iter_mut().find(|f| f.name == name).unwrap();
        assert!(file.source.contains(from));
        file.source = file.source.replace(from, to);
        file.sha256 = sha256(&file.source);
        validate(&changed)?;
        assert_eq!(propose(&mut build, changed).unwrap_err().code, "not-proved");
    }

    let data = bundle
        .files
        .iter_mut()
        .find(|f| f.name == "./catalog.json")
        .unwrap();
    data.source = data.source.replace("10.5", "11.5");
    data.sha256 = sha256(&data.source);
    fs::write(dir.join("graph.json"), bundle.encoded()?)?;
    assert_eq!(
        Bundle::read(&dir, Some(&paths)).unwrap_err().code,
        "input-mismatch"
    );
    assert!(prove(&build, &Bundle::read(&dir, None)?).is_err());
    bundle.profile = Profile::Live;
    bundle.model_sha256 = Profile::Live.model_id();
    fs::write(dir.join("graph.json"), bundle.encoded()?)?;
    assert_eq!(Bundle::read(&dir, None).unwrap_err().code, "invalid-bundle");
    Ok(())
}

#[test]
fn kernel_checks_inputs_results_and_order() -> Result<()> {
    let mut build = build(Duration::from_secs(90))?;
    let temp = tempfile::tempdir()?;
    let dest = temp.path().join("proof");
    let mut bundle = propose(&mut build, load(&examples())?)?;
    assert_eq!(
        bundle.evidence.evaluation_order,
        fixture()?.evidence.evaluation_order
    );
    assert_eq!(bundle.evidence.assertions, 8);
    assert_eq!(bundle.profile, Profile::Live);
    assert_eq!(
        bundle.model_sha256,
        "fece0d597f6898b6dc27f2fe4e9c5234a3a80225b6b3c9322b2a84317f3ea2f2"
    );
    assert!(
        !build
            .gates
            .contains_key("JsProof.Test262.ModuleNamespace.claim")
    );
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
        propose(&mut build, bundle.files).unwrap_err().code,
        "not-proved"
    );
    let root = load(&examples()[..1])?;

    assert_eq!(propose(&mut build, root).unwrap_err().code, "not-proved");

    // The private extension is added once to the same fresh directory.
    let files = ["entry.mjs", "store.js"].map(|f| format!("examples/esm/namespace/{f}"));
    let mut extended = propose(&mut build, load(&files)?)?;
    assert_eq!(extended.profile, Profile::Namespace);
    assert_ne!(extended.model_sha256, reloaded.model_sha256);
    assert_eq!(extended.evidence.assertions, 12);
    assert_eq!(
        extended.evidence.evaluation_order,
        ["./store.js", "./entry.mjs"]
    );
    let dest = temp.path().join("namespace");
    let verified_ext = verified(&build, &extended, "verify", Some(&dest))?;
    let saved = Bundle::read(&dest, Some(&files))?;
    let replay = verified(&build, &saved, "replay", None)?;
    assert!(
        build
            .gates
            .contains_key("JsProof.Test262.ModuleNamespace.Claim.executed")
    );
    assert_eq!(
        verified_ext.json["certificateSha256"],
        replay.json["certificateSha256"]
    );
    assert_eq!(verified_ext.json["profile"], "namespace-modules-v1");
    assert_eq!(
        verified_ext.json["proofAudit"],
        json!({"ClosedGraph.checked":["propext"]})
    );

    extended.profile = Profile::Live;
    fs::write(dest.join("graph.json"), extended.encoded()?)?;
    assert_eq!(
        Bundle::read(&dest, None).unwrap_err().code,
        "invalid-bundle"
    );
    extended.model_sha256 = Profile::Live.model_id();
    assert!(prove(&build, &extended).is_err());

    // Shortening the loop still gives a true program. Replay must reject
    // the original count even with every source digest updated.
    let mut edited = saved;
    let entry = &mut edited.files[0];
    entry.source = entry.source.replace("keys.length + 2", "keys.length + 1");
    entry.sha256 = sha256(&entry.source);
    validate(&edited.files)?;
    assert!(prove(&build, &edited).is_err());
    edited.evidence.assertions -= 1;
    prove(&build, &edited)?;
    let entry = &mut edited.files[0];
    entry.source = entry
        .source
        .replace("store.__proto__, 7", "store.__proto__, null");
    entry.sha256 = sha256(&entry.source);
    assert!(prove(&build, &edited).is_err());
    assert_eq!(
        propose(&mut build, edited.files).unwrap_err().code,
        "not-proved"
    );

    assert!(!build.gates.contains_key("JsProof.Test262.ModuleMeta.claim"));
    let files = ["entry.mjs", "owner.js"].map(|f| format!("examples/esm/meta/{f}"));
    let mut metadata = propose(&mut build, load(&files)?)?;
    assert_eq!(metadata.profile, Profile::Meta);
    assert_eq!(metadata.evidence.assertions, 10);
    assert_eq!(
        metadata.evidence.evaluation_order,
        ["./owner.js", "./entry.mjs"]
    );
    assert_ne!(metadata.model_sha256, edited.model_sha256);
    let dest = temp.path().join("meta");
    let checked = verified(&build, &metadata, "verify", Some(&dest))?;
    let saved = Bundle::read(&dest, Some(&files))?;
    let replay = verified(&build, &saved, "replay", None)?;
    assert_eq!(
        checked.json["certificateSha256"],
        replay.json["certificateSha256"]
    );
    assert_eq!(checked.json["profile"], "import-meta-modules-v1");
    assert!(
        build
            .gates
            .contains_key("JsProof.Test262.ModuleMeta.eval_error")
    );
    assert_eq!(
        checked.json["proofAudit"],
        json!({"ClosedGraph.checked":["propext"]})
    );
    metadata.evidence.assertions -= 1;
    assert!(prove(&build, &metadata).is_err());
    metadata.evidence.assertions += 1;
    // The imported function resolves import.meta at its definition site.
    let changed = &mut metadata.files[0];
    changed.source = changed
        .source
        .replace("notSameValue(owner()", "sameValue(owner()");
    changed.sha256 = sha256(&changed.source);
    validate(&metadata.files)?;
    assert!(prove(&build, &metadata).is_err());
    // A well-formed syntax example must not mint a metadata certificate
    // when it contains no executed assertion.
    let bare = "import.meta;";
    let syntax = Bundle::new(
        Profile::Meta,
        vec![File {
            name: "./entry.mjs".into(),
            source: bare.into(),
            sha256: sha256(bare),
        }],
        Evidence {
            evaluation_order: vec!["./entry.mjs".into()],
            assertions: 0,
        },
    );
    assert!(prove(&build, &syntax).is_err());
    assert_eq!(
        propose(&mut build, syntax.files).unwrap_err().code,
        "not-proved"
    );

    // No extension can shadow a previous import or audit theorem.
    for (names, gates) in [
        (&[("SyNTax", "")][..], &["New.theorem"][..]),
        (
            &[("Example", "")][..],
            &["JsProof.Test262.ModuleNamespace.claim"][..],
        ),
    ] {
        assert_eq!(
            build
                .add_modules(names, NAMESPACE_AUDIT, gates)
                .unwrap_err()
                .code,
            "audit"
        );
    }
    Ok(())
}
