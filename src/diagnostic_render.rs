use super::{local, span::safe};
use crate::{Error, Report, Result, argument};
use serde_json::{Value, json};
use std::{
    env,
    io::{self, IsTerminal},
    path::{Path, PathBuf},
    process::ExitCode,
};

fn flag(args: &mut Vec<String>, name: &str) -> bool {
    args.iter().position(|s| s == name).is_some_and(|index| {
        args.remove(index);
        true
    })
}

#[derive(Debug, Default)]
pub(crate) struct Options {
    human: bool,
    details: bool,
    ja: bool,
    root: Option<PathBuf>,
    emitted: Option<PathBuf>,
    labels: Vec<(String, String, String)>,
}

impl Options {
    pub(crate) fn parse(args: &mut Vec<String>) -> Result<Self> {
        let human = flag(args, "--human");
        let json = flag(args, "--json");
        if human && json {
            return Err(Error::new("usage", "choose --human or --json"));
        }
        let details = flag(args, "--lean-details");
        let ja = match argument(args, "--lang")?.as_deref() {
            Some("ja") => true,
            Some("en") => false,
            Some(_) => return Err(Error::new("usage", "--lang accepts en or ja")),
            None => ["LC_ALL", "LC_MESSAGES", "LANG"]
                .into_iter()
                .filter_map(|key| env::var(key).ok())
                .find(|s| !s.is_empty())
                .is_some_and(|s| s == "ja" || s.starts_with("ja_") || s.starts_with("ja-")),
        };
        let mut options = Self {
            human: human || (!json && io::stdout().is_terminal()),
            details,
            ja,
            ..Self::default()
        };
        options.labels(args);
        Ok(options)
    }

    // Display names only. The bytes and all positions come from the
    // already-read inputs, including on a snapshot-only replay.
    fn labels(&mut self, args: &[String]) {
        let Some(kind) = args.first().map(String::as_str) else {
            return;
        };
        let mut values = vec![];
        let mut spec = None;
        let mut i = if matches!(kind, "replay" | "verify") {
            1
        } else {
            2
        };
        let replay = args.get(i - 1).is_some_and(|s| s == "replay");
        let mut sources = !replay;
        while let Some(value) = args.get(i) {
            if value == "--source" {
                sources = true;
            } else if value.starts_with("--") {
                i += 1;
                if let Some(path) = args.get(i) {
                    match value.as_str() {
                        "--spec" => spec = Some(path),
                        "--emitted" => self.emitted = Some(path.into()),
                        _ => {}
                    }
                }
            } else if sources {
                values.push(value);
            }
            i += 1;
        }
        if kind == "package" {
            self.root = values.first().map(|s| PathBuf::from(*s));
            return;
        }
        if let Some(spec) = spec {
            values.push(spec);
        }
        for pair in values.chunks_exact(2) {
            if let Some(name) = Path::new(pair[0]).file_name().and_then(|p| p.to_str()) {
                self.labels
                    .push((name.to_owned(), pair[0].clone(), pair[1].clone()));
            }
        }
    }

    fn address(&self, span: &mut Value) {
        let Some(module) = span["module"].as_str() else {
            return;
        };
        let contract = span["origin"] == "contract";
        let file = if span["origin"] == "emitted" {
            self.emitted
                .as_deref()
                .unwrap_or_else(|| Path::new(module))
                .display()
                .to_string()
        } else if let Some(root) = &self.root {
            root.join(span["file"].as_str().unwrap_or(module))
                .display()
                .to_string()
        } else if let Some((_, src, spec)) = self.labels.iter().find(|t| t.0 == module) {
            if contract { spec.clone() } else { src.clone() }
        } else if contract {
            format!("{module} (contract)")
        } else {
            module.to_owned()
        };
        span["file"] = json!(safe(&file));
    }

    fn tr<'a>(&self, en: &'a str, ja: &'a str) -> &'a str {
        if self.ja { ja } else { en }
    }

    fn violation(&self, issue: &Value) -> (String, String, Vec<String>, String) {
        let target = local(text(issue, "target"));
        let actual = arguments(&issue["arguments"]);
        let condition = expression(&issue["condition"], 0);
        let callee = format!("{target}({actual})");
        let mut notes = vec![format!(
            "{}  {}({})",
            self.tr("input", "入力"),
            local(text(issue, "function")),
            arguments(&issue["inputs"])
        )];
        if let Some(stack) = issue["stack"].as_array() {
            let mut trace = stack
                .iter()
                .filter_map(Value::as_str)
                .map(local)
                .collect::<Vec<_>>();
            trace.push(target);
            notes.push(format!(
                "{}  {}",
                self.tr("calls", "呼び出し"),
                trace.join(" → ")
            ));
        }
        let title = if self.ja {
            format!("{callee} は引数の条件を満たしません")
        } else {
            format!("{callee} violates the argument contract")
        };
        let label = if issue["caller"].is_null() {
            self.tr(
                "The failing execution starts here",
                "この関数から始まる実行で失敗",
            )
            .to_owned()
        } else if self.ja {
            format!("ここでは {condition} が必要です")
        } else {
            format!("requires {condition}")
        };
        let help = if let Some(var) = nonzero(&issue["condition"]) {
            if self.ja {
                format!("{target} を呼ぶ前に {var} が 0n の場合を処理してください。")
            } else {
                format!("Handle {var} equal to 0n before calling {target}.")
            }
        } else if self.ja {
            format!("{target} の呼び出し前に {condition} を満たすか確認してください。")
        } else {
            format!("Check {condition} before calling {target}.")
        };
        if issue["caller"].is_null() {
            notes.push(format!(
                "{}  {}",
                self.tr("required", "必要な条件"),
                condition
            ));
        }
        (title, label, notes, help)
    }

    fn post(&self, issue: &Value) -> (String, String, Vec<String>, String) {
        let function = local(text(issue, "function"));
        let args = arguments(&issue["inputs"]);
        let title = if self.ja {
            format!("{function}({args}) の結果が仕様と異なります")
        } else {
            format!("{function}({args}) does not meet its result contract")
        };
        let expected = if issue["expected"].is_null() {
            &issue["post"]
        } else {
            &issue["expected"]
        };
        let observed = completion(&issue["actual"]);
        let wanted = completion(expected);
        let mut notes = vec![];
        if !wanted.is_empty() {
            notes.push(format!("{}  {wanted}", self.tr("expected", "期待した結果")));
        }
        if !observed.is_empty() {
            notes.push(format!("{}  {observed}", self.tr("received", "実際の結果")));
        }
        (
            title,
            if issue["returnedExpression"] == true {
                self.tr(
                    "this expression gives the reported result",
                    "この式の結果が仕様と異なります",
                )
            } else {
                self.tr("function with the failing result", "結果が異なる関数")
            }
            .into(),
            notes,
            self.tr(
                "Check the return value or exception for this input against the postcondition.",
                "この入力での戻り値や例外を、契約の post と照らし合わせてください。",
            )
            .into(),
        )
    }
    fn problem(&self, issue: &Value) -> (String, String, Vec<String>, String) {
        let code = text(issue, "code");
        let msg = text(issue, "detail");
        let tr = |en, ja| self.tr(en, ja);
        let mut extra = true;
        let (title, help) = match code {
            "budget-exhausted" => (
                tr(
                    "The step budget ran out before execution finished",
                    "実行が終わる前にステップ数の上限に達しました",
                ),
                tr(
                    "Increase --budget up to 512. No counterexample was established.",
                    "--budget を最大 512 まで増やせます。反例は確認されていません。",
                ),
            ),
            "timeout" => (
                tr(
                    "The verifier reached its time limit",
                    "検証が時間制限に達しました",
                ),
                tr(
                    "Try a smaller input or increase --timeout-ms. The result is unknown.",
                    "入力を小さくするか --timeout-ms を増やしてください。正しさは未判定です。",
                ),
            ),
            "open-precondition" => (
                tr(
                    "A public function requires an extra input condition",
                    "公開関数に追加の入力条件があります",
                ),
                tr(
                    "Handle the restricted case at the public boundary and keep the stronger condition on an internal helper.",
                    "公開関数で例外となる入力を処理し、追加条件は内部関数の契約に指定してください。",
                ),
            ),
            "missing-contract" => (
                tr(
                    "A function is missing its contract",
                    "関数に対応する契約がありません",
                ),
                tr(
                    "Add an entry under functions using the emitted local name, including for private helpers.",
                    "非公開関数を含め、コード中の関数名と一致する項目を functions に追加してください。",
                ),
            ),
            "extra-contract" => (
                tr(
                    "The contract names an undeclared function",
                    "契約に対応する関数が見つかりません",
                ),
                tr(
                    "Check the local names after bundling and remove stale entries.",
                    "バンドル後の関数名と契約の一覧を照合してください。",
                ),
            ),
            "invalid-contract" | "argument-mismatch" | "unbound-argument" => (
                tr("The contract could not be checked", "契約を読み取れません"),
                tr(
                    "Check parameter names, argument kinds and the types of expressions in pre and post.",
                    "引数名と型、pre と post の式を確認してください。",
                ),
            ),
            "undefined-post" | "undefined-pre" => (
                tr(
                    "The contract expression has no defined value for this input",
                    "この入力で契約の式を評価できません",
                ),
                tr(
                    "Check for division by zero in the contract.",
                    "契約の式にゼロ除算がないか確認してください。",
                ),
            ),
            "empty-precondition" => (
                tr(
                    "No admissible input satisfies the precondition",
                    "事前条件を満たす入力がありません",
                ),
                tr(
                    "Check for contradictory requirements.",
                    "条件に矛盾がないか確認してください。",
                ),
            ),
            "unsupported-literal" => (
                tr(
                    "Unsupported literal in this proof profile",
                    "この検証方式では扱えないリテラルです",
                ),
                tr(
                    "This profile accepts decimal BigInt literals such as 42n. Changing a Number to a BigInt changes JavaScript semantics.",
                    "ここで扱える数値は 42n のような十進 BigInt です。Number と BigInt は別の型です。",
                ),
            ),
            "unsupported-syntax" | "unsupported-source" | "unsupported-token"
            | "invalid-export" | "unsupported-type" | "invalid-binding" => (
                tr(
                    "The verifier cannot model this syntax or type",
                    "この構文または型は現在の検証範囲外です",
                ),
                tr(
                    "Check the supported grammar. An unsupported program has no proof verdict.",
                    "対応する文法を確認してください。プログラムの正しさは未判定です。",
                ),
            ),
            "missing-module" | "invalid-import" => (
                tr(
                    "The imported module could not be resolved",
                    "読み込み先のモジュールを解決できません",
                ),
                tr(
                    "Use an explicit relative .js or .mjs path inside the package.",
                    "パッケージ内の .js または .mjs ファイルを相対パスで指定してください。",
                ),
            ),
            "unused-module" => (
                tr(
                    "A file is unreachable from every public entry",
                    "どの公開入口からも到達できないファイルがあります",
                ),
                tr(
                    "Check the exports map and the package contents.",
                    "exports と配布対象のファイルを確認してください。",
                ),
            ),
            "missing-export" | "unexpected-export" | "duplicate-export" => (
                tr(
                    "The public export names do not match",
                    "公開する名前が一致しません",
                ),
                tr(
                    "Check named exports, aliases and the selected subpath.",
                    "名前付きエクスポート、別名、指定したサブパスを確認してください。",
                ),
            ),
            "unresolved-call" | "unbound-name" | "private-import" => (
                tr(
                    "A referenced name cannot be resolved",
                    "参照先の名前を解決できません",
                ),
                tr(
                    "Check the declaration and import aliases in this module.",
                    "このモジュールの宣言と import の別名を確認してください。",
                ),
            ),
            "program-mismatch" | "contract-mismatch" | "unpaired-function" => (
                tr(
                    "The emitted code could not be matched to the package",
                    "生成コードとパッケージの対応を確認できません",
                ),
                tr(
                    "Compare function bodies and imports. Inlining and tree shaking can prevent this structural check.",
                    "関数本体と呼び出し先を確認してください。インライン化や未使用コードの削除で対応を取れない場合もあります。",
                ),
            ),
            "input-mismatch" | "invalid-bundle" => (
                tr(
                    "The proof does not match these inputs",
                    "証明データと現在の入力が一致しません",
                ),
                tr(
                    "Check the source, manifest, contracts and verifier version before regenerating the proof.",
                    "ソース、契約、マニフェスト、検証器のバージョンを照合してください。",
                ),
            ),
            "proof-unchecked" => (
                tr(
                    "The verifier could not establish this claim",
                    "この仕様は証明できませんでした",
                ),
                tr(
                    "No counterexample was established. Review the contract or use --lean-details to inspect the proof failure.",
                    "反例は確認されていません。契約を確認するか、--lean-details で証明の詳細を表示してください。",
                ),
            ),
            "tool-failure" | "interrupted" | "audit" | "output-limit" => (
                tr(
                    "Proof checking did not finish successfully",
                    "証明の検査を完了できませんでした",
                ),
                tr(
                    "The result is unknown. Use --lean-details to inspect the verifier output.",
                    "正しさは未判定です。--lean-details で検証器の出力を確認できます。",
                ),
            ),
            "recursive-call" => (
                tr(
                    "This profile cannot verify recursive calls",
                    "この検証方式は再帰呼び出しに対応していません",
                ),
                tr(
                    "Check whether the descent or flow profile covers the program.",
                    "descent または flow で扱えるか確認してください。",
                ),
            ),
            "usage" => (
                tr(
                    "Invalid command arguments",
                    "コマンドの引数を確認してください",
                ),
                "js-proof --help",
            ),
            _ => {
                extra = false;
                (
                    if msg.is_empty() {
                        tr("Verification is incomplete", "検証は完了していません")
                    } else {
                        msg
                    },
                    "",
                )
            }
        };
        let mut notes = vec![];
        if extra && !msg.is_empty() && (!internal(code) || self.details) && code != "usage" {
            notes.push(safe(msg));
        }
        (safe(title), String::new(), notes, help.into())
    }

    fn describe(&self, d: &mut Value) {
        for key in ["primary", "related"] {
            if d[key].is_object() {
                self.address(&mut d[key]);
            }
        }
        let (message, label, notes, help) = match text(d, "code") {
            "call-precondition" if d["target"].is_string() => self.violation(d),
            "postcondition" => self.post(d),
            _ => self.problem(d),
        };
        d["message"] = json!(message);
        d["label"] = json!(label);
        d["notes"] = json!(notes);
        d["help"] = json!(help);
    }

    pub(super) fn enrich(&self, report: &mut Report) {
        let data = &mut report.json;
        let mut diagnostics = data
            .get_mut("diagnostics")
            .map(Value::take)
            .and_then(|v| {
                if let Value::Array(arr) = v {
                    Some(arr)
                } else {
                    None
                }
            })
            .unwrap_or_default();
        if let Some(errors) = data.get("errors").and_then(Value::as_array) {
            for e in errors {
                let code = text(e, "code");
                let mut d = json!({"code":code,"kind":category(code),"primary":e.get("location")});
                if self.details || !internal(code) {
                    d["detail"] = json!(text(e, "message"));
                }
                diagnostics.push(d);
            }
        }
        if diagnostics.is_empty() && report.code != 0 {
            let code = if report.code == 1 {
                "counterexample"
            } else {
                "not-proved"
            };
            diagnostics.push(json!({"code":code,"kind":category(code),"detail":
                if report.code==1 {self.tr("The verifier found a counterexample","反例が見つかりました")}
                else{self.tr("Verification is incomplete","検証は完了していません")}}));
        }
        for issue in &mut diagnostics {
            self.describe(issue);
        }
        if !diagnostics.is_empty() {
            data["diagnostics"] = Value::Array(diagnostics);
        }
        if !self.details {
            redact(data, self);
        }
    }
    pub(super) fn human_report(&self, report: &Report) -> String {
        let mut lines = vec![];
        if let Some(issues) = report.json["diagnostics"].as_array() {
            for d in issues {
                if !lines.is_empty() {
                    lines.push(String::new());
                }
                let prefix = match text(d, "kind") {
                    "counterexample" => self.tr("error", "エラー"),
                    "unsupported" => self.tr("unsupported", "未対応"),
                    "unknown" => self.tr("not proved", "未判定"),
                    _ => self.tr("error", "エラー"),
                };
                lines.push(format!(
                    "{prefix}[{}]  {}",
                    safe(text(d, "code")),
                    safe(text(d, "message"))
                ));
                snippet(&mut lines, &d["primary"], text(d, "label"));
                let related = &d["related"];
                if related.is_object() {
                    let what = match (text(d, "code"), text(related, "origin")) {
                        ("call-precondition", "contract") => {
                            self.tr("required by this precondition", "この事前条件が必要です")
                        }
                        ("postcondition", _) => self.tr(
                            "expected by this contract",
                            "この事後条件が期待されています",
                        ),
                        _ => self.tr("declared here", "ここで宣言されています"),
                    };
                    snippet(&mut lines, related, what);
                }
                if let Some(notes) = d["notes"].as_array() {
                    for note in notes.iter().filter_map(Value::as_str) {
                        lines.push(format!("   = {}", safe(note)));
                    }
                }
                let help = text(d, "help");
                if !help.is_empty() {
                    lines.push(format!(
                        "   = {}  {}",
                        self.tr("help", "ヒント"),
                        safe(help)
                    ));
                }
            }
        }
        if lines.is_empty() {
            let message = if report.code == 0 {
                self.tr("Verification succeeded", "検証に成功しました")
            } else {
                self.tr("Verification is incomplete", "検証は完了していません")
            };
            lines.push(message.into());
            if let Some(n) = report.json["coverage"]["functions"].as_u64() {
                lines.push(format!("{}  {n}", self.tr("functions", "検証した関数")));
            }
        }
        lines.join("\n")
    }

    pub(crate) fn print(&self, mut report: Report) -> ExitCode {
        self.enrich(&mut report);
        if self.human {
            let rendered = self.human_report(&report);
            if report.code == 0 {
                println!("{rendered}");
            } else {
                eprintln!("{rendered}");
            }
        } else {
            println!("{}", serde_json::to_string_pretty(&report.json).unwrap());
        }
        ExitCode::from(report.code)
    }
}

fn text<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key].as_str().unwrap_or("")
}
fn internal(code: &str) -> bool {
    matches!(
        code,
        "tool-failure" | "proof-unchecked" | "interrupted" | "audit" | "timeout" | "output-limit"
    )
}
fn category(code: &str) -> &'static str {
    if code == "counterexample" {
        "counterexample"
    } else if internal(code)
        || matches!(
            code,
            "budget-exhausted"
                | "not-proved"
                | "proof-limit"
                | "program-mismatch"
                | "unpaired-function"
        )
    {
        "unknown"
    } else if code.starts_with("unsupported-") || matches!(code, "recursive-call" | "parser-limit")
    {
        "unsupported"
    } else {
        "input"
    }
}

fn redact(data: &mut Value, options: &Options) {
    match data {
        Value::Object(obj) => {
            if let Some(code) = obj.get("code").and_then(Value::as_str)
                && internal(code)
                && !obj.contains_key("kind")
                && obj.contains_key("message")
            {
                let message = options.problem(&json!({"code":code})).0;
                obj.insert("message".into(), Value::String(message));
            }
            for v in obj.values_mut() {
                redact(v, options);
            }
        }
        Value::Array(xs) => {
            for x in xs {
                redact(x, options);
            }
        }
        _ => {}
    }
}

fn snippet(lines: &mut Vec<String>, span: &Value, label: &str) {
    let Some(line) = span["line"].as_u64() else {
        return;
    };
    let column = span["column"].as_u64().unwrap_or(1);
    let width = line.to_string().len().max(2);
    lines.push(format!(
        "  --> {}:{line}:{column}",
        safe(text(span, "file"))
    ));
    lines.push(format!("{:width$} |", ""));
    lines.push(format!(
        "{line:width$} | {}",
        safe(text(span, "sourceLine"))
    ));
    let suffix = if label.is_empty() {
        String::new()
    } else {
        format!("  {}", safe(label))
    };
    lines.push(format!(
        "{:width$} | {}{suffix}",
        "",
        safe(text(span, "underline"))
    ));
}

fn arguments(v: &Value) -> String {
    v.as_array()
        .map(|a| {
            a.iter()
                .map(|x| expression(x, 0))
                .collect::<Vec<_>>()
                .join(", ")
        })
        .unwrap_or_default()
}

fn expression(v: &Value, depth: u8) -> String {
    if depth > 12 {
        return "…".to_owned();
    }
    if let Some(s) = v.as_str() {
        return safe(s.strip_prefix('$').unwrap_or(s));
    }
    if let Some(items) = v.as_array().map(Vec::as_slice) {
        let nested = |x: &Value| expression(x, depth + 1);
        if let [op, a, b] = items {
            let operand = match op.as_str() {
                Some("ne") => Some("!=="),
                Some("truncDiv") => Some("/"),
                Some("add") => Some("+"),
                Some("sub") => Some("-"),
                Some("mul") => Some("*"),
                _ => None,
            };
            if let Some(sign) = operand {
                let value = format!("{} {sign} {}", nested(a), nested(b));
                return if depth > 0 {
                    format!("({value})")
                } else {
                    value
                };
            }
        }
        if let [op, c, a, b] = items
            && op == "if"
        {
            return format!("({} ? {} : {})", nested(c), nested(a), nested(b));
        }
        return format!(
            "[{}]",
            items.iter().map(nested).collect::<Vec<_>>().join(", ")
        );
    }
    v.to_string()
}

fn nonzero(v: &Value) -> Option<&str> {
    let [op, a, b] = v.as_array()?.as_slice() else {
        return None;
    };
    if op != "ne" {
        return None;
    }
    if a == "0n" {
        b.as_str()?.strip_prefix('$')
    } else if b == "0n" {
        a.as_str()?.strip_prefix('$')
    } else {
        None
    }
}

fn completion(v: &Value) -> String {
    if let Some(result) = v.get("return") {
        format!("return {}", expression(result, 0))
    } else if let Some(thrown) = v.get("throw") {
        format!("throw {}", expression(thrown, 0))
    } else if v.is_null() {
        String::new()
    } else {
        expression(v, 0)
    }
}
