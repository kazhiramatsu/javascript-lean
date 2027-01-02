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
