//! Run the same Flow reader on the same source snapshots without importing
//! execution semantics, a contract or a trusted proof. An accepted file has
//! passed the reader only. This path has no way to emit proof evidence.
use super::*;
use serde_json::Value;

const MODEL: &[Module] = embedded!(
    NumberValue,
    Syntax,
    TextValue,
    ValueLogic,
    ValueInput,
    ValueDomain,
    ObjectModel,
    NumberPrecision,
    NumberOrder,
    Test262DecimalGrid,
    Test262DecimalRound,
    Test262Decimal,
    Test262Number,
    Test262ConstantNumbers,
    ValueSource,
    Test262Source,
    Test262PropertySyntax,
    ObjectAccess,
    ObjectRules,
    Test262Assert,
    Test262PropertyHelper,
    Test262PropertySites,
    Test262Properties,
    Test262Methods,
    Test262Globals,
    Test262ConstantSyntax,
    Test262ConstantSites,
    Test262ConstantProbe,
    Test262NumberSurfaceConstants,
    FlowSyntax,
    Test262NumericText,
    Test262NumericTextRules,
    Test262NumeralSeparator,
    Test262NumeralValue,
    TestNegativeGrammar,
    TestNegativeLex,
    TestNegativeHeader,
    Test262RuntimeLex,
    Test262NumeralLex,
    Test262DecimalEquiv,
    Test262NumberTextGrid,
    Test262NumberText,
    Test262RoundMVWindow,
    Test262RoundMV,
    FlowNumeral,
    FlowLex,
    FlowExpr,
    FlowScope,
    FlowLexical,
    FlowSource,
    FlowFiles,
    FlowPlan,
    FlowRun,
    ObjectDescriptor,
    ObjectToDescriptor,
    ObjectCompound,
    ObjectCompoundOrder,
    ObjectAssignPlan,
    ObjectToPrimitive,
    ObjectToPrimitiveLaws,
    ObjectExoticPrimitive,
    ObjectCompoundBinary,
    Test262ObjectBoxNumbers,
    Test262NumberExponent,
    NumberArithmetic,
    FlowNumber,
    Test262BinaryBits,
    Machine,
    Correspondence,
    FlowPrimitive,
    ObjectAssignTrace,
    ObjectAssign,
    ObjectAssignOrder,
    ObjectKeys,
    ObjectEffects,
    ObjectAssignOrdinary,
    ObjectAssignFrame,
    ObjectAssignBox,
    ObjectArrayLength,
    ObjectArrayTrim,
    ObjectArrayBlock,
    ObjectArrayWrite,
    ObjectArrayAssign,
    ObjectArrayIndex,
    ObjectArrayCreate,
    ObjectArraySearchWindow,
    ObjectArraySearchProbe,
    ObjectArraySearchScan,
    ObjectArraySearchMatch,
    ObjectArraySearch,
    ObjectArrayCallbackPlan,
    FlowRealm,
    FlowWorld,
    FlowLink,
    FlowParseSite,
    FlowParseReport,
);

const AUDIT: &str = include_str!("../lean/FlowParseReportAudit.lean");
const REPORT: &str = include_str!("../lean/FlowParseReport.lean");

#[derive(serde::Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Owner {
    file_index: usize,
    eof: Option<usize>,
}

#[derive(serde::Deserialize)]
#[serde(tag = "status", rename_all = "lowercase", deny_unknown_fields)]
enum Receipt {
    Parsed {
        files: usize,
        functions: usize,
    },
    Rejected {
        code: String,
        message: String,
        site: Value,
        owner: Option<Owner>,
    },
}

enum Outcome {
    Parsed(usize),
    Rejected(Error),
}

fn decode(input: &Snapshot, others: &[Snapshot], raw: &str) -> Result<Outcome> {
    let invalid = || Error::new("audit", "unexpected Flow reader report");
    match serde_json::from_str::<Receipt>(raw).map_err(|_| invalid())? {
        Receipt::Parsed { files, functions } if files == others.len() + 1 => {
            Ok(Outcome::Parsed(functions))
        }
        Receipt::Rejected {
            code,
            message,
            site,
            owner,
        } if matches!(
            code.as_str(),
            "flow-binding"
                | "flow-catch"
                | "flow-comment"
                | "flow-delete"
                | "flow-duplicate"
                | "flow-free"
                | "flow-getter"
                | "flow-limit"
                | "flow-link"
                | "flow-loop"
                | "flow-number"
                | "flow-path"
                | "flow-private"
                | "flow-setter"
                | "flow-static"
                | "flow-string"
                | "flow-super"
                | "flow-syntax"
                | "flow-tdz"
                | "flow-token"
                | "flow-write"
        ) && !message.is_empty() =>
        {
            // A rejected file may have no token. Never move a linking
            // failure to the entry or use the end of a different file.
            let err = if let Some(owner) = owner {
                if !site.is_null() || code == "flow-link" {
                    return Err(invalid());
                }
                let src = std::iter::once(input)
                    .chain(others)
                    .nth(owner.file_index)
                    .ok_or_else(invalid)?;
                let unclosed = code == "flow-syntax" && message == "unterminated block";
                if owner.eof != unclosed.then_some(src.source.len()) {
                    return Err(invalid());
                }
                let mut error = Error::new(&code, message);
                if let Some(end) = owner.eof {
                    let mark = crate::diagnostics::end_of_input(src, end).ok_or_else(invalid)?;
                    error.location = Some(Box::new(mark));
                } else {
                    error.source_module = Some(src.module.clone());
                }
                error
            } else if site.is_null() {
                Error::new(&code, message)
            } else {
                if site["code"] != code || site["message"] != message {
                    return Err(invalid());
                }
                crate::diagnostics::flow_parse(input, others, &format!("site {site}"))
                    .ok_or_else(invalid)?
            };
            Ok(Outcome::Rejected(err))
        }
        _ => Err(invalid()),
    }
}

fn read_report(
    build: &Build,
    cwd: &Path,
    input: &Snapshot,
    others: &[Snapshot],
    includes: &str,
    header: &str,
) -> Result<Outcome> {
    let reader = reader_call(includes);
    let driver = format!(
        "import Lean.Elab.Term\n{header}\nopen JsProof.Flow.ParseReport\n#eval IO.println ({reader})\n"
    );
    fs::write(cwd.join("FlowParseDiagnostic.lean"), driver)?;
    let raw = build.lean(cwd, "FlowParseDiagnostic", &["./FlowParseDiagnostic.lean"])?;
    decode(input, others, &raw)
}

// Only after the normal input binding failed. If the reader succeeds or
// its report is unusable, keep the original verifier failure unchanged.
pub(super) fn explain(
    build: &Build,
    cwd: &Path,
    input: &Snapshot,
    others: &[Snapshot],
    includes: &str,
) -> Option<Error> {
    compile(build, cwd, "FlowParseSite", PARSE_SITE).ok()?;
    match read_report(build, cwd, input, others, includes, REPORT).ok()? {
        Outcome::Rejected(e) => Some(e),
        Outcome::Parsed(_) => None,
    }
}

fn run(args: Vec<String>, data: &mut Value) -> Result<Outcome> {
    let (timeout, input, deps) = source_inputs(args)?;
    data["module"] = json!(input.module);
    data["sources"] = json!(source_info(&input, &deps));
    let build = Build::for_modules(timeout, MODEL, AUDIT, &gates(AUDIT)?)?;
    data["modelAudit"] = json!(build.gates);
    data["run"] = json!({"threads":1,"lean":build.version,"timeoutMs":timeout.as_millis(),
        "coldMs":build.cold_ms,"modules":MODEL.len()});
    let start = Instant::now();
    let job = build.job(&input)?;
    let includes = write_dependencies(job.path(), &deps)?;
    let found = read_report(
        &build,
        job.path(),
        &input,
        &deps,
        &includes,
        "import FlowParseReport",
    )?;
    data["run"]["readMs"] = json!(start.elapsed().as_millis());
    Ok(found)
}

pub(super) fn dispatch(args: Vec<String>) -> Report {
    let mut data = json!({
        "schema":"js-lean.flow-parse/1","profile":"flow-reader-v1","command":"parse",
        "mode":"strict-module","ok":false,"status":"unknown","goal":null,"modelAudit":{},
        "proofAudit":{},"executedTrustedProof":false,"terminationProved":false,
        "prefixSafetyProved":false,"behaviorProved":false,"errors":[],
        "scope":"Only the strict Flow reader and explicit module links were checked. No JavaScript behavior was proved."
    });
    let mut code = 2;
    match run(args, &mut data) {
        Ok(Outcome::Parsed(n)) => {
            data["coverage"] =
                json!({"modules":data["sources"].as_array().map_or(0,Vec::len),"functions":n});
            data["status"] = json!("parsed");
            data["ok"] = json!(true);
            code = 0;
        }
        Ok(Outcome::Rejected(e)) => {
            data["status"] = json!("rejected");
            data["errors"] = json!([e]);
        }
        Err(e) => data["errors"] = json!([e]),
    };
    Report { code, json: data }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn package_flow_reader_rejects_forged_success_and_ambiguous_spans() {
        let input = Snapshot {
            module: "demo.mjs".into(),
            source: "@".into(),
            spec: String::new(),
            paths: None,
        };
        let decode_one = |text: &str| decode(&input, &[], text);
        assert!(matches!(
            decode_one(r#"{"status":"parsed","files":1,"functions":2}"#),
            Ok(Outcome::Parsed(2))
        ));
        for raw in [
            "site null",
            r#"{"status":"proved","files":1,"functions":0}"#,
            r#"{"status":"parsed","files":2,"functions":0}"#,
            r#"{"status":"parsed","files":1,"functions":0,"proof":true}"#,
            r#"{"status":"rejected","code":"flow-postcondition","message":"test","site":null}"#,
            r#"{"status":"rejected","code":"flow-link","message":"missing","site":null,"owner":{"fileIndex":0,"eof":null}}"#,
            r#"{"status":"rejected","code":"flow-free","message":"name","site":null,"owner":{"fileIndex":1,"eof":null}}"#,
            r#"{"status":"rejected","code":"flow-free","message":"name","site":null,"owner":{"fileIndex":0,"eof":1}}"#,
            r#"{"status":"rejected","code":"flow-syntax","message":"unterminated block","site":null,"owner":{"fileIndex":0,"eof":0}}"#,
            r#"{"status":"rejected","code":"flow-token","message":"bad","site":{"fileIndex":0,"offset":0,"code":"flow-token","message":"bad"},"owner":{"fileIndex":0,"eof":null}}"#,
            r#"{"status":"rejected","code":"flow-token","message":"bad","site":{"fileIndex":0,"offset":0,"code":"flow-syntax","message":"bad"}}"#,
        ] {
            assert!(decode_one(raw).is_err());
        }
        let owner = r#"{"status":"rejected","code":"flow-free","message":"unresolved name typo","site":null,"owner":{"fileIndex":0,"eof":null}}"#;
        assert!(
            matches!(decode_one(owner), Ok(Outcome::Rejected(e)) if e.location.is_none() && e.source_module.as_deref() == Some("demo.mjs"))
        );
        let unknown = r#"{"status":"rejected","code":"flow-link","message":"missing","site":null}"#;
        assert!(matches!(decode_one(unknown),Ok(Outcome::Rejected(e)) if e.location.is_none()));
    }

    #[test]
    fn package_parse_never_accepts_a_proof_option() {
        for flag in ["--trusted-proof", "--out", "--integers"] {
            let r = dispatch(vec!["file.mjs".into(), flag.into(), "Proof.lean".into()]);
            assert_eq!(r.code, 2);
            assert_eq!(r.json["status"], "unknown");
            assert_eq!(r.json["executedTrustedProof"], false);
            assert_eq!(r.json["behaviorProved"], false);
            assert!(r.json["goal"].is_null());
        }
    }
}
