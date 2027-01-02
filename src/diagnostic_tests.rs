use super::{Options, graph, span};
use crate::{Report, Result};
use serde_json::json;

#[test]
fn package_source_positions_distinguish_bytes_utf16_and_display_cells() {
    let text = "first\r\nsecond\r\t漢😀  outer(inner(x))\n";
    let at = text.find("outer").unwrap();
    let place = span::call("top.mjs", text, at).unwrap();
    assert_eq!((place.line, place.column), (3, 7));
    assert_eq!(
        place.underline,
        format!("{}{}", " ".repeat(10), "~".repeat(15))
    );
    assert_eq!(&text[place.offset..place.end_offset], "outer(inner(x))");
    assert_eq!(place.end_column, 22);
    assert!(span::token("x", text, text.find('漢').unwrap() + 1).is_none());
    assert!(span::token("x", text, text.len() + 1).is_none());
    let lines = "choose(// )\r\n  other(x))";
    let mark = span::call("a.js", lines, 0).unwrap();
    assert_eq!(mark.end_line, 2);
    assert_eq!(mark.end_offset, lines.len());
    assert_eq!(mark.underline, "~".repeat(mark.source_line.len()));
    assert!(span::call("a.js", "choose(a;", 0).is_none());
    let long = format!("{}late(x)", "a".repeat(2048));
    let end = span::call("test.js", &long, 2048).unwrap();
    assert!(end.source_line.starts_with('…'));
    assert_eq!(end.underline.trim(), "~~~~~~~");
    assert!(end.underline.len() < 130);
    assert!(!span::safe("\x1b[0mBad\u{202e}").contains(['\x1b', '\u{202e}']));
}

#[test]
fn package_cropped_diagnostic_measures_the_visible_text() {
    use unicode_width::UnicodeWidthStr;
    for prefix in [
        "👩‍💻".repeat(100),
        format!("/*👩‍💻{}*/ ", " ".repeat(80)),
        format!("{}\t// 👨‍👩‍👧‍👦 漢", "a".repeat(128)),
    ] {
        let text = format!("{prefix}@{}", "z".repeat(200));
        let span = span::token("demo.js", &text, prefix.len()).unwrap();
        let (left, _) = span.source_line.split_once('@').unwrap();
        assert!(left.starts_with('…'));
        assert!(span.source_line.ends_with('…'));
        assert_eq!(span.underline, format!("{}~", " ".repeat(left.width())));
        assert_eq!(span.column, prefix.encode_utf16().count() + 1);
        assert_eq!(&text[span.offset..span.end_offset], "@");
    }
}

#[test]
fn package_contract_location_honors_repeated_expressions() {
    let text = r#"{"functions":[
        {"name":"first","pre":true,"post":{"return":"$x"}},
        {"name":"second","pre":true,"post":{"return":"$x"}}]}"#;
    let mark = span::contract("file.js", text, "second", true).unwrap();
    assert_eq!(mark.line, 3);
    assert_eq!(mark.offset, text.rfind("true").unwrap());
    assert_eq!(&text[mark.offset..mark.end_offset], "true");
    assert!(span::contract("file.js", text, "missing", false).is_none());
}

#[test]
fn package_cli_hides_proof_internals_and_preserves_classification() -> Result<()> {
    let err = "Replay (exit status 1) LinkedReplay.lean:8:4: error: unsolved goals";
    let make = || Report {
        code: 2,
        json: json!({
            "status":"unknown","errors":[{"code":"proof-unchecked","message":err}],
            "claims":[{"reason":{"code":"proof-unchecked","message":err}}]
        }),
    };
    let mut brief = make();
    let opts = Options::parse(&mut vec!["--human".into()])?;
    opts.enrich(&mut brief);
    let rendered = opts.human_report(&brief);
    assert!(rendered.contains("not proved"));
    assert!(rendered.contains("No counterexample was established"));
    assert!(!brief.json.to_string().contains("LinkedReplay.lean"));
    let mut detail = make();
    let verbose = Options::parse(&mut vec!["--human".into(), "--lean-details".into()])?;
    verbose.enrich(&mut detail);
    assert!(verbose.human_report(&detail).contains("LinkedReplay.lean"));
    assert_eq!(brief.json["status"], detail.json["status"]);
    assert_eq!(brief.code, detail.code);
    assert!(Options::parse(&mut vec!["--human".into(), "--json".into()]).is_err());
    Ok(())
}

#[test]
fn package_contract_names_include_package_relative_directories() -> Result<()> {
    let module = "internal/math.mjs";
    let spec = r#"{"module":"math.mjs"}"#;
    let place = span::range(module, "contract", spec, 10, 20).unwrap();
    let mut report = Report {
        code: 2,
        json: json!({
            "errors":[{"code":"module-mismatch", "message":"wrong module name","location":place}]
        }),
    };
    let opts = Options::parse(&mut vec![
        "package".into(),
        "verify".into(),
        "dist".into(),
        "--human".into(),
    ])?;
    opts.enrich(&mut report);
    let output = opts.human_report(&report);
    assert!(output.contains("dist/internal/math.mjs.contract.json"));
    assert!(output.contains(r#"Set "module" to "internal/math.mjs""#));
    Ok(())
}

#[test]
fn package_ambiguous_site_falls_back_to_a_declaration() {
    let src = "function f(x){return g(x)+g(x);}";
    let graph_data = vec![("a.mjs".to_owned(), src.to_string(), "{}".to_owned())];
    let mut data = json!({"declarations":[
        {"name":"a.mjs::f","offset":0},{"name":"a.mjs::g","offset":100}],
        "violation":{"function":"a.mjs::f","args":["0n"],"target":"a.mjs::g","actual":["0n"]}
    });
    graph(&mut data, &graph_data, &json!(null), &json!({}));
    let d = &data["diagnostics"][0];
    assert!(d["caller"].is_null());
    assert_eq!(d["primary"]["offset"], 9);
    assert!(d["related"].is_null());
}

#[test]
fn package_throw_with_local_bindings_does_not_blame_the_return() {
    let src = "export function f(x){const one=1n;const q=one/x;return q+1n;}";
    let file = ("test.mjs".into(), src.into(), "{}".into());
    let mut claim = json!({
        "name":"f","offset":0,"verdict":"refuted",
        "witness":{"args":["0n"],"completion":{"throw":"RangeError"}}
    });
    let thrown = super::single_claim::witness(&claim, &file).unwrap();
    assert_eq!(thrown["returnedExpression"], false);
    assert_eq!(thrown["primary"]["offset"], src.find("f(").unwrap());
    assert_eq!(thrown["actual"]["throw"], "RangeError");

    // A normal completion establishes that the return expression ran.
    claim["witness"] = json!({"args":["1n"],"completion":{"return":"2n"}});
    let returned = super::single_claim::witness(&claim, &file).unwrap();
    assert_eq!(returned["returnedExpression"], true);
    assert_eq!(returned["primary"]["offset"], src.find("q+1n").unwrap());
}

#[test]
fn package_only_the_throwing_declaration_needs_a_direct_return() {
    let src = "export const f=x=>{const q=1n/x;return q;}, g=x=>1n/x;";
    let files = vec![("a.mjs".into(), src.into(), "{}".into())];
    let mut data = json!({
        "declarations":[{"name":"a.mjs::f","offset":0},
                        {"name":"a.mjs::g","offset":src.find("g=").unwrap()}],
        "claims":[
            {"name":"a.mjs::f","verdict":"refuted","sample":["0n"],"actual":{"throw":"RangeError"}},
            {"name":"a.mjs::g","verdict":"refuted","sample":["0n"],"actual":{"throw":"RangeError"}}
        ]
    });
    graph(&mut data, &files, &json!(null), &json!({}));
    let issues = &data["diagnostics"];
    assert_eq!(issues[0]["returnedExpression"], false);
    assert_eq!(issues[0]["primary"]["offset"], src.find("f=").unwrap());
    assert_eq!(issues[1]["returnedExpression"], true);
    assert_eq!(issues[1]["primary"]["offset"], src.rfind("1n/x").unwrap());
}

#[test]
fn package_flow_output_respects_the_scope_and_source_names() -> Result<()> {
    let mut args = [
        "flow",
        "refute",
        "--with",
        "src/lib.mjs",
        "src/main.mjs",
        "--trusted-proof",
        "Wrong.lean",
        "--human",
    ]
    .map(String::from)
    .to_vec();
    let options = Options::parse(&mut args)?;
    let mark = span::token("lib.mjs", "export function run(x) {}", 16);
    let mut report = Report {
        code: 1,
        json: json!({
            "counterexample":{"entry":4,"reason":"divergence"},
            "diagnostics":[{"kind":"counterexample", "code":"flow-divergence", "entry":4,
                "primary":mark, "function":"run"}]
        }),
    };
    options.enrich(&mut report);
    let rendered = options.human_report(&report);
    assert!(rendered.contains("An allowed call to run does not terminate"));
    assert!(rendered.contains("src/lib.mjs:1:17"));
    assert!(rendered.contains("~~~  Execution starts here"));
    assert!(!rendered.contains("Wrong.lean"));
    assert!(!rendered.contains("timeout"));
    let partial = Report {
        code: 0,
        json: json!({"status":"partial-correctness"}),
    };
    assert!(
        options
            .human_report(&partial)
            .contains("Termination remains open")
    );
    Ok(())
}

#[test]
fn package_caller_links_require_a_matching_chain_and_binding() {
    let text = "function root(x){return walk(x);}function leaf(x){return walk(x);}";
    let dep = "function forward(x){return divide(x);}function divide(x){return 1n/x;}";
    let files = vec![
        ("a.mjs".to_owned(), text.to_owned(), String::new()),
        ("b.mjs".to_owned(), dep.to_owned(), String::new()),
    ];
    let data = json!({
        "declarations":[{"name":"a.mjs::root","offset":0},
            {"name":"a.mjs::leaf","offset":text.find("function leaf").unwrap()},
            {"name":"b.mjs::forward","offset":0},
            {"name":"b.mjs::divide","offset":dep.find("function divide").unwrap()}],
        "imports":[{"module":"a.mjs","local":"walk","target":"b.mjs::forward"}],
        "violation":{"function":"a.mjs::root","args":["0n"],"target":"b.mjs::divide","actual":["0n"]}
    });
    let pos = dep.find("divide(x)").unwrap();
    let chain = json!({"stack":["a.mjs::root","b.mjs::forward"],
        "caller":"b.mjs::forward","target":"b.mjs::divide","offset":pos,
        "frames":[{"caller":"a.mjs::root","target":"b.mjs::forward","offset":text.find("walk").unwrap()},
            {"caller":"b.mjs::forward","target":"b.mjs::divide","offset":pos}]});
    let mut report = data.clone();
    graph(&mut report, &files, &chain, &json!({}));
    let mark = &report["diagnostics"][0];
    assert_eq!(mark["primary"]["offset"], pos);
    assert_eq!(mark["callers"][0]["location"]["module"], "a.mjs");
    for problem in 0..6 {
        let mut bad = chain.clone();
        let mut report = data.clone();
        match problem {
            0 => bad["frames"][0]["target"] = json!("a.mjs::leaf"),
            1 => bad["frames"][0]["offset"] = json!(text.rfind("walk").unwrap()),
            2 => bad["frames"][1]["offset"] = json!(pos + 1),
            3 => bad["frames"] = json!([]),
            4 => report["imports"][0]["local"] = json!("another"),
            _ => bad["stack"][0] = json!("a.mjs::leaf"),
        }
        graph(&mut report, &files, &bad, &json!({}));
        let d = &report["diagnostics"][0];
        assert_eq!(d["primary"]["offset"], 9);
        assert_eq!(d["callers"], json!([]));
        assert!(d["caller"].is_null());
    }
}

#[test]
fn package_batch_positions_stay_with_the_correct_source_and_hide_lean_output() -> Result<()> {
    let mut args = [
        "flow",
        "batch",
        "--integers",
        "a/test.mjs",
        "--trusted-proof",
        "a/Test.lean",
        "b/test.mjs",
        "--trusted-proof",
        "b/Test.lean",
        "--human",
    ]
    .map(String::from)
    .to_vec();
    let mut error = crate::Error::new("flow-syntax", "const needs an initializer");
    error.location = span::token("test.mjs", "const y;", 7).map(Box::new);
    error.lean_details = Some("FlowInput.lean:24: internal message".to_owned());
    let make = || Report {
        code: 2,
        json: json!({"schema":"js-lean.flow-batch/1","cases":[
        {"ok":true,"module":"test.mjs","sources":[{}]},
        {"ok":false,"module":"test.mjs","sources":[{}],"errors":[error]}]}),
    };
    let mut report = make();
    let options = Options::parse(&mut args)?;
    options.enrich(&mut report);
    let output = options.human_report(&report);
    assert!(output.contains("b/test.mjs:1:8"));
    assert!(output.contains("const needs an initializer"));
    assert!(!output.contains("a/test.mjs"));
    assert_eq!(report.json["diagnostics"][0]["caseIndex"], 1);
    assert!(!report.json.to_string().contains("FlowInput.lean"));
    let mut report = make();
    args.push("--lean-details".to_owned());
    let detailed = Options::parse(&mut args)?;
    detailed.enrich(&mut report);
    assert!(detailed.human_report(&report).contains("FlowInput.lean"));
    Ok(())
}
