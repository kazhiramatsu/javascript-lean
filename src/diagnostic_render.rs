use super::{local, span::safe};
use crate::{Error, Report, Result};
use serde_json::{Value, json};
use std::{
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
    linked: bool,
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
        let report_only = args.iter().take(2).any(|s| {
            matches!(
                s.as_str(),
                "suite" | "bench" | "diff" | "infer" | "init" | "batch"
            )
        });
        let mut options = Self {
            human: human || (!report_only && !json && io::stdout().is_terminal()),
            details,
            linked: args.first().is_some_and(|a| a == "linked"),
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
            if kind == "flow" && value == "--integers" {
                i += 1;
                continue;
            }
            if value == "--source" {
                sources = true;
            } else if value.starts_with("--") {
                i += 1;
                if let Some(path) = args.get(i) {
                    match value.as_str() {
                        "--spec" => spec = Some(path),
                        "--emitted" => self.emitted = Some(path.into()),
                        "--with" if kind == "flow" => values.push(path),
                        _ => {}
                    }
                }
            } else if sources {
                values.push(value);
            }
            i += 1;
        }
        if kind == "flow" {
            for src in values {
                if let Some(name) = Path::new(src).file_name().and_then(|p| p.to_str()) {
                    self.labels
                        .push((name.to_owned(), src.clone(), String::new()));
                }
            }
            return;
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
        if span["origin"] == "proof" {
            span["file"] = json!(safe(text(span, "file")));
            return;
        }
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

    fn violation(&self, issue: &Value) -> (String, String, Vec<String>, String) {
        let id = text(issue, "target");
        let target = issue["spelling"].as_str().unwrap_or_else(|| local(id));
        let actual = arguments(&issue["arguments"]);
        let condition = expression(&issue["condition"], 0);
        let callee = format!("{target}({actual})");
        let mut notes = vec![format!(
            "input  {}({})",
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
            notes.push(format!("calls  {}", trace.join(" → ")));
        }
        if local(id) != target
            && let Some((file, name)) = id.split_once("::")
        {
            notes.push(format!("{target} refers to {name} in {file}"));
        }
        if let Some(i) = issue["elementIndex"]
            .as_u64()
            .and_then(|i| usize::try_from(i).ok())
            && let Some(item) = issue["inputs"][0].get(i)
        {
            notes.push(format!("array element [{i}] is {}", expression(item, 0)));
        }
        let title = format!("{callee} violates the argument contract");
        let label = if issue["caller"].is_null() {
            "The failing execution starts here".to_owned()
        } else {
            format!("requires {condition}")
        };
        let help = if let Some(var) = nonzero(&issue["condition"]) {
            if issue["callback"].is_string() {
                format!("Map an imported helper that handles 0n before calling {target}.")
            } else if issue["directArgument"] == var {
                format!("Handle the case where {var} === 0n before calling {target}.")
            } else {
                format!("Pass a nonzero BigInt for parameter {var} of {target}.")
            }
        } else {
            format!("Check {condition} before calling {target}.")
        };
        if issue["caller"].is_null() {
            notes.push(format!("required  {condition}"));
        }
        (title, label, notes, help)
    }

    fn post(&self, issue: &Value) -> (String, String, Vec<String>, String) {
        let function = local(text(issue, "function"));
        let args = arguments(&issue["inputs"]);
        let title = format!("{function}({args}) does not meet its result contract");
        let expected = if issue["expected"].is_null() {
            &issue["post"]
        } else {
            &issue["expected"]
        };
        let observed = completion(&issue["actual"]);
        let wanted = completion(expected);
        let mut notes = vec![];
        if let (Some(lhs), Some(rhs), Some(k)) = (
            issue["lhs"].as_str(),
            issue["rhs"].as_str(),
            issue["post"]["scale"].as_str(),
        ) {
            notes.push(format!("{k} × return value should be {lhs}, got {rhs}"));
        } else if !wanted.is_empty() {
            notes.push(format!("expected  {wanted}"));
        }
        if !observed.is_empty() {
            notes.push(format!("received  {observed}"));
        }
        (
            title,
            if issue["returnedExpression"] == true {
                "this expression gives the reported result"
            } else {
                "function with the failing result"
            }
            .into(),
            notes,
            "Check the return value or exception for this input against the postcondition.".into(),
        )
    }
    fn problem(&self, issue: &Value) -> (String, String, Vec<String>, String) {
        let code = text(issue, "code");
        let msg = text(issue, "detail");
        let mut extra = true;
        let (title, help) = match code {
            "flow-proof" => (
                "The supplied proof is incomplete or invalid",
                "Check this step against the current code and contract. No JavaScript counterexample was established.",
            ),
            "flow-comment" => (
                "A block comment is still open at the end of the file",
                "Close the comment with */.",
            ),
            "flow-private" => (
                "Invalid private name or class element",
                "Check the name and the class that declares it.",
            ),
            "flow-link" => (
                "A sibling module or a named export is missing",
                "List each sibling with --with and check its exported names.",
            ),
            "flow-free" => (
                "Flow could not resolve a name in this module",
                "Check the declaration and any imported binding used by this function.",
            ),
            "flow-tdz" => (
                "A binding is used before initialization",
                "Move the use after the declaration and its initializer.",
            ),
            "flow-string" => (
                "Flow could not read this string literal",
                "Check the closing quote and escape sequences.",
            ),
            "flow-number" => (
                "Flow could not read this numeric literal",
                "Check the digits, separators and any BigInt suffix.",
            ),
            "flow-token" => (
                "Flow does not support this character here",
                "Check the highlighted character and the supported JavaScript syntax.",
            ),
            "flow-limit" => (
                "Flow reached the parser limit",
                "Check a smaller module. No counterexample was established.",
            ),
            "flow-link" => (
                "Flow could not link the supplied modules",
                "Check each named export and include the required sibling modules with --with.",
            ),
            "flow-syntax" if msg == "unterminated block" && issue["primary"].is_object() => (
                "A block is still open at the end of the file",
                "Check for a missing closing brace (}).",
            ),
            "flow-syntax" if !issue["primary"].is_object() => (
                "Flow could not parse this JavaScript",
                "Check the module syntax. Some valid JavaScript is outside the supported subset.",
            ),
            "flow-syntax" => (
                "Flow could not parse this JavaScript",
                "Check this token and the preceding syntax. Some valid JavaScript is outside the supported subset.",
            ),
            "budget-exhausted" => (
                "The step budget ran out before execution finished",
                "Increase --budget up to 512. No counterexample was established.",
            ),
            "timeout" => (
                "The verifier reached its time limit",
                "Try a smaller input or increase --timeout-ms. The result is unknown.",
            ),
            "open-precondition" => (
                "A public function requires an extra input condition",
                "Handle the restricted case at the public boundary and keep the stronger condition on an internal helper.",
            ),
            "call-precondition" => (
                "The verifier could not establish a required argument condition",
                "Check which inputs reach the call. No counterexample was established.",
            ),
            "module-mismatch" => (
                "The contract names a different module",
                "Set module to the exact JavaScript file name, including the extension.",
            ),
            "duplicate-key" => (
                "This JSON property is defined more than once",
                "Keep a single definition for this property.",
            ),
            "duplicate-contract" => (
                "This function has more than one contract",
                "Keep a single entry for each function.",
            ),
            "missing-contract" => (
                "A function is missing its contract",
                "Add an entry under functions using the emitted local name, including for private helpers.",
            ),
            "extra-contract" => (
                "The contract names an undeclared function",
                "Check the local names after bundling and remove stale entries.",
            ),
            "argument-mismatch" => (
                "The contract parameters do not match the function declaration",
                "Check the parameter names and number of arguments against the JavaScript signature.",
            ),
            "unbound-argument" => (
                "The contract refers to an unknown parameter",
                "Use the parameter name from args with a leading $ in the expression.",
            ),
            "invalid-contract" => (
                "The contract could not be checked",
                "Check parameter names, argument kinds and the types of expressions in pre and post.",
            ),
            "undefined-post" | "undefined-pre" => (
                "The contract expression has no defined value for this input",
                "Check for division by zero in the contract.",
            ),
            "empty-precondition" => (
                "No admissible input satisfies the precondition",
                "Check for contradictory requirements.",
            ),
            "unsupported-literal" => (
                "Unsupported literal in this proof profile",
                "This profile accepts decimal BigInt literals such as 42n. Changing a Number to a BigInt changes JavaScript semantics.",
            ),
            "unsupported-syntax" | "unsupported-source" | "unsupported-token"
            | "invalid-export" | "unsupported-type" | "invalid-binding" => (
                "The verifier cannot model this syntax or type",
                "Check the supported grammar. An unsupported program has no proof verdict.",
            ),
            "missing-module" if self.linked => (
                "The imported module was not supplied",
                "Pass the sibling JavaScript file and its contract as another MODULE CONTRACT pair to linked verify.",
            ),
            "invalid-import" if self.linked => (
                "The import path is unsupported",
                "Use a relative path to a sibling .js or .mjs file, including the extension.",
            ),
            "missing-module" | "invalid-import" => (
                "The imported module could not be resolved",
                "Use an explicit relative .js or .mjs path inside the package.",
            ),
            "unused-module" => (
                "A file is unreachable from every public entry",
                "Check the exports map and the package contents.",
            ),
            "missing-export" | "unexpected-export" | "duplicate-export" => (
                "The public export names do not match",
                "Check named exports, aliases and the selected subpath.",
            ),
            "unresolved-call" | "unbound-name" | "private-import" => (
                "A referenced name cannot be resolved",
                "Check the declaration and import aliases in this module.",
            ),
            "program-mismatch"
            | "contract-mismatch"
            | "unpaired-function"
            | "unpaired-output"
            | "unmatched-output"
            | "function-count"
            | "invalid-pruning"
            | "call-site-mismatch"
            | "inconsistent-pairing" => (
                "The emitted code could not be matched to the package",
                "Check the selected exports and their callees. Inlining or removing a reachable call can prevent this comparison.",
            ),
            "input-mismatch" | "invalid-bundle" => (
                "The proof does not match these inputs",
                "Check the source, manifest, contracts and verifier version before regenerating the proof.",
            ),
            "proof-unchecked" => (
                "The verifier could not establish this claim",
                "No counterexample was established. Review the contract or use --lean-details to inspect the proof failure.",
            ),
            "tool-failure" | "interrupted" | "audit" | "output-limit" => (
                "Proof checking did not finish successfully",
                "The result is unknown. Use --lean-details to inspect the verifier output.",
            ),
            "recursive-call" => (
                "This profile cannot verify recursive calls",
                "Check whether the descent or flow profile covers the program.",
            ),
            "usage" => ("Invalid command arguments", "js-proof --help"),
            _ => {
                extra = false;
                (
                    if msg.is_empty() {
                        "Verification is incomplete"
                    } else {
                        msg
                    },
                    "",
                )
            }
        };
        let mut notes = vec![];
        if let Some(module) = issue["sourceModule"].as_str() {
            let source = self
                .labels
                .iter()
                .find(|f| f.0 == module)
                .map_or(module, |f| &f.1);
            notes.push(format!("source  {}", safe(source)));
        }
        let label = match code {
            "flow-syntax" | "flow-proof" => msg,
            "flow-comment" => "end of file",
            _ => "",
        };
        if extra
            && !msg.is_empty()
            && (!internal(code) || self.details)
            && (code != "usage" || !msg.contains(['\n', '\r']))
            && (!code.starts_with("flow-")
                || matches!(code, "flow-free" | "flow-tdz" | "flow-private"))
        {
            notes.push(safe(msg));
        }
        if self.details
            && let Some(details) = issue["leanDetails"].as_str()
        {
            notes.push(safe(details));
        }
        if !label.is_empty() && !issue["primary"].is_object() {
            notes.push(safe(label));
        }
        let help = if code == "module-mismatch"
            && let Some(module) = issue["primary"]["module"].as_str()
        {
            format!(
                "Set \"module\" to {} in this contract.",
                json!(safe(module))
            )
        } else {
            help.to_owned()
        };
        (safe(title), safe(label), notes, help)
    }

    fn describe(&self, d: &mut Value) {
        for key in ["primary", "related"] {
            if d[key].is_object() {
                self.address(&mut d[key]);
            }
        }
        if let Some(callers) = d.get_mut("callers").and_then(Value::as_array_mut) {
            for call in callers {
                self.address(&mut call["location"]);
            }
        }
        let (message, label, notes, help) = match text(d, "code") {
            "call-precondition" if d["kind"] == "counterexample" => self.violation(d),
            "call-precondition" if d["target"].is_string() => {
                let target = text(d, "target");
                let label = if d["condition"].is_null() {
                    String::new()
                } else {
                    format!("requires {}", expression(&d["condition"], 0))
                };
                let mut calls = d["stack"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_str)
                    .collect::<Vec<_>>();
                calls.push(target);
                (
                    format!("Could not establish the argument condition for {target}"),
                    label,
                    vec![format!("calls  {}", calls.join(" → "))],
                    "Check which inputs can reach this call. No counterexample was established."
                        .to_string(),
                )
            }
            "postcondition" => self.post(d),
            "flow-precondition" | "flow-postcondition" | "flow-divergence" => flow_issue(d),
            _ => self.problem(d),
        };
        d["message"] = json!(message);
        d["label"] = json!(label);
        d["notes"] = json!(notes);
        d["help"] = json!(help);
    }

    fn errors(&self, data: &Value, diagnostics: &mut Vec<Value>) {
        if let Some(errors) = data.get("errors").and_then(Value::as_array) {
            for e in errors {
                let code = text(e, "code");
                let mut d = json!({"code":code,"kind":category(code),"primary":e.get("location")});
                if code.starts_with("flow-")
                    && !d["primary"].is_object()
                    && let Some(module) = e["sourceModule"].as_str()
                {
                    d["sourceModule"] = json!(module);
                }
                if e["related"].is_object() {
                    d["related"] = e["related"].clone();
                }
                if code == "call-precondition" && e["target"].is_string() && e["site"].is_object() {
                    for k in ["target", "stack", "condition", "callers"] {
                        d[k] = e[k].clone();
                    }
                }
                if self.details || !internal(code) {
                    d["detail"] = json!(text(e, "message"));
                }
                if self.details
                    && let Some(details) = e.get("leanDetails")
                {
                    d["leanDetails"] = details.clone();
                }
                diagnostics.push(d);
            }
        }
    }

    // A batch can contain different files with the same basename. Limit
    // each lookup to the source paths of that invocation, in CLI order.
    fn batch_errors(&self, data: &Value) -> Vec<Value> {
        let mut collected = vec![];
        let mut start = 0;
        if data["schema"] == "js-lean.flow-batch/1"
            && let Some(rows) = data["cases"].as_array()
        {
            for (index, row) in rows.iter().enumerate() {
                let end = start + row["sources"].as_array().map_or(0, Vec::len);
                let options = Self {
                    details: self.details,
                    labels: self.labels.get(start..end).unwrap_or_default().to_vec(),
                    ..Self::default()
                };
                start = end;
                let mut issues = vec![];
                options.errors(row, &mut issues);
                for mut d in issues {
                    options.describe(&mut d);
                    d["caseIndex"] = json!(index);
                    let file = options
                        .labels
                        .first()
                        .map_or_else(|| text(row, "module"), |item| item.1.as_str());
                    if let Some(notes) = d["notes"].as_array_mut() {
                        notes.push(json!(format!("batch entry {}  {}", index + 1, safe(file))));
                    }
                    collected.push(d);
                }
            }
        }
        collected
    }

    pub(crate) fn enrich(&self, report: &mut Report) {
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
        self.errors(data, &mut diagnostics);
        let batch = self.batch_errors(data);
        if diagnostics.is_empty() && batch.is_empty() && report.code != 0 {
            let code = if report.code == 1 {
                "counterexample"
            } else {
                "not-proved"
            };
            diagnostics.push(json!({"code":code,"kind":category(code),"detail":
                if report.code==1 {"The verifier found a counterexample"}
                else{"Verification is incomplete"}}));
        }
        for issue in &mut diagnostics {
            self.describe(issue);
        }
        diagnostics.extend(batch);
        if !diagnostics.is_empty() {
            data["diagnostics"] = Value::Array(diagnostics);
        }
        if !self.details {
            redact(data, self);
        }
    }
    pub(crate) fn human_report(&self, report: &Report) -> String {
        let mut lines = vec![];
        if let Some(issues) = report.json["diagnostics"].as_array() {
            for d in issues {
                if !lines.is_empty() {
                    lines.push(String::new());
                }
                let prefix = match text(d, "kind") {
                    "unsupported" => "unsupported",
                    "unknown" => "not proved",
                    _ => "error",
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
                        ("call-precondition", "contract") => "required by this precondition",
                        ("postcondition", _) => "expected by this contract",
                        (_, "source") if d["primary"]["origin"] == "emitted" => {
                            "corresponding code in the package"
                        }
                        _ => "declared here",
                    };
                    snippet(&mut lines, related, what);
                }
                if let Some(callers) = d["callers"].as_array() {
                    for call in callers {
                        snippet(&mut lines, &call["location"], text(call, "label"));
                    }
                }
                if let Some(notes) = d["notes"].as_array() {
                    for note in notes.iter().filter_map(Value::as_str) {
                        lines.push(format!("   = {}", safe(note)));
                    }
                }
                let help = text(d, "help");
                if !help.is_empty() {
                    lines.push(format!("   = help  {}", safe(help)));
                }
            }
        }
        if lines.is_empty() {
            let message = if report.code != 0 {
                "Verification is incomplete"
            } else if report.json["status"] == "partial-correctness" {
                "Partial correctness proved. Termination remains open."
            } else if report.json["command"] == "parse" {
                "Parsed the strict module input. No behavior was proved."
            } else if report.json["command"] == "init" {
                "Created the proof template. Verification is still required."
            } else {
                "Verification succeeded"
            };
            lines.push(message.into());
            if let Some(n) = report.json["coverage"]["functions"].as_u64() {
                lines.push(format!("functions  {n}"));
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
fn flow_issue(issue: &Value) -> (String, String, Vec<String>, String) {
    let slot = issue["entry"].as_u64().unwrap_or_default();
    let entry = issue["function"]
        .as_str()
        .map(str::to_owned)
        .unwrap_or_else(|| format!("exported entry #{slot}"));
    let (message, help) = match text(issue, "code") {
        "flow-precondition" => (
            format!("A call or construction inside {entry} violates a precondition"),
            "Trace this entry's calls and check the arguments and receiver required by each target.",
        ),
        "flow-postcondition" => (
            format!("The result or final state of {entry} violates its postcondition"),
            "Compare the return value, exception and final heap with the contract for this entry.",
        ),
        _ => (
            format!("An allowed call to {entry} does not terminate"),
            "Check how loops and recursive calls make progress on every allowed input.",
        ),
    };
    let label = if issue["returnExpression"] == true {
        "Return expression of the checked entry"
    } else {
        "Execution starts here"
    };
    (
        message,
        label.into(),
        vec![format!("entry  #{slot} in declaration order")],
        help.into(),
    )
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
                | "call-precondition"
                | "not-proved"
                | "proof-limit"
                | "flow-limit"
                | "flow-proof"
                | "program-mismatch"
                | "contract-mismatch"
                | "invalid-pruning"
                | "inconsistent-pairing"
                | "call-site-mismatch"
                | "function-count"
                | "unpaired-output"
                | "unmatched-output"
                | "unpaired-function"
        )
    {
        "unknown"
    } else if code.starts_with("unsupported-")
        || matches!(
            code,
            "recursive-call"
                | "parser-limit"
                | "flow-syntax"
                | "flow-token"
                | "flow-number"
                | "flow-string"
        )
    {
        "unsupported"
    } else {
        "input"
    }
}

fn redact(data: &mut Value, options: &Options) {
    match data {
        Value::Object(obj) => {
            if obj.contains_key("code") {
                obj.remove("leanDetails");
            }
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
    if let Some(bits) = v["bits"].as_str()
        && bits.len() == 16
        && let Ok(raw) = u64::from_str_radix(bits, 16)
    {
        let n = f64::from_bits(raw);
        if n.is_infinite() {
            return if n.is_sign_positive() {
                "Infinity".into()
            } else {
                "-Infinity".into()
            };
        }
        return n.to_string();
    }
    if let Some(units) = v["utf16"].as_array()
        && let Some(chars) = units
            .iter()
            .map(|u| u16::try_from(u.as_u64()?).ok())
            .collect::<Option<Vec<_>>>()
    {
        let mut text = String::from("\"");
        for part in char::decode_utf16(chars) {
            match part {
                Ok('"') => text.push_str("\\\""),
                Ok('\\') => text.push_str("\\\\"),
                Ok(c) if c.is_control() => text.push_str(&format!("\\u{:04X}", u32::from(c))),
                Ok(c) => text.push(c),
                Err(e) => text.push_str(&format!("\\u{:04X}", e.unpaired_surrogate())),
            }
        }
        text.push('"');
        return safe(&text);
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
