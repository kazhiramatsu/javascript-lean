//! Presentation is downstream of proof checking. A diagnostic can never
//! upgrade an unknown result or alter a certificate or an exit status.
#[path = "diagnostic_calls.rs"]
mod calls;
#[path = "diagnostic_contract.rs"]
mod contract;
#[path = "diagnostic_flow.rs"]
mod flow_issue;
#[path = "diagnostic_proof.rs"]
mod proof;
#[path = "diagnostic_render.rs"]
mod render;
#[path = "diagnostic_return.rs"]
mod returned;
#[path = "diagnostic_single.rs"]
mod single_claim;
#[path = "diagnostic_span.rs"]
mod span;
#[cfg(test)]
#[path = "diagnostic_tests.rs"]
mod tests;

use crate::{Error, Snapshot};
pub(crate) use flow_issue::{flow, flow_parse};
pub(crate) use proof::proof_script;
pub(crate) use render::Options;
use serde_json::{Value, json};
pub(crate) use span::Span;

type File = (String, String, String);

pub(crate) fn end_of_input(source: &Snapshot, end: usize) -> Option<Span> {
    if end != source.source.len() {
        return None;
    }
    span::range(&source.module, "source", &source.source, end, end)
}

// The alignment proof compares two independently parsed modules. Source
// and output offsets are never interchangeable, even for identical names.
fn difference_span(
    module: &str,
    source: &str,
    at: usize,
    id: Option<&str>,
    token: Option<usize>,
    use_return: bool,
) -> Option<Span> {
    let decl = id.and_then(|name| span::declaration(module, source, at, local(name)));
    if let Some(pos) = token.filter(|&pos| pos >= at && pos < source.len())
        && decl.is_some()
        && let Some(place) = span::token(module, source, pos)
    {
        return Some(place);
    }
    if use_return
        && let Some(name) = id
        && let Some(r) = returned::expression(source, at, local(name))
    {
        return span::range(module, "source", source, r.start, r.end);
    }
    decl.or_else(|| span::token(module, source, at))
}

pub(crate) fn emitted(error: &mut Error, module: &str, source: &str, graph: &[File], data: &Value) {
    let Some(at) = offset(data) else { return };
    let hint = &data["comparison"];
    let use_return = hint["useReturn"] == true;
    if let Some(mut mark) = difference_span(
        module,
        source,
        at,
        data["function"].as_str(),
        position(hint, "outputToken"),
        use_return,
    ) {
        mark.origin = "emitted".into();
        error.location = Some(Box::new(mark));
    }
    if let Some(id) = hint["source"].as_str()
        && let Some(file) = row(graph, id)
        && let Some(decl) = position(hint, "declaration")
    {
        error.related = difference_span(
            &file.0,
            &file.1,
            decl,
            Some(id),
            position(hint, "sourceToken"),
            use_return,
        )
        .map(Box::new);
    }
}

fn row<'a>(files: &'a [File], id: &str) -> Option<&'a File> {
    let file = id.split_once("::")?.0;
    files.iter().find(|x| x.0 == file)
}

fn function<'a>(report: &'a Value, id: &str) -> Option<&'a Value> {
    report
        .get("declarations")?
        .as_array()?
        .iter()
        .find(|d| d["name"] == id)
}

pub(super) fn local(id: &str) -> &str {
    id.rsplit_once("::").map_or(id, |(_, n)| n)
}

fn position(item: &Value, key: &str) -> Option<usize> {
    item.get(key)?.as_u64()?.try_into().ok()
}

fn offset(item: &Value) -> Option<usize> {
    position(item, "offset")
}

fn mapped(file: &File, m: &Value, id: &str) -> Option<Span> {
    if m["name"] != id {
        return None;
    }
    span::mapping(
        &file.0,
        &file.1,
        position(m, "receiverOffset")?,
        position(m, "callbackOffset")?,
    )
}

fn problem_span(file: &File, code: &str, message: &str, at: Option<usize>) -> Option<Span> {
    if let Some(mark) = contract::contract_problem(file, code, message, at) {
        return mark;
    }
    let pos = at?;
    if matches!(
        code,
        "budget-exhausted" | "proof-limit" | "not-proved" | "call-precondition"
    ) && let Some(place) = span::declaration(&file.0, &file.1, pos, local(message))
    {
        return Some(place);
    }
    span::token(&file.0, &file.1, pos)
}

fn declaration(file: &File, decl: &Value) -> Option<Span> {
    span::declaration(
        &file.0,
        &file.1,
        offset(decl)?,
        local(decl.get("name")?.as_str()?),
    )
}

// Bind the position to the checked source, the actual target and a
// well-formed sequence of qualified declaration names. If no precise
// site is available, label only the declaration that has the bad input.
fn violation(report: &Value, files: &[File], site: &Value) -> Option<Value> {
    let v = report.get("violation")?;
    let entry = v.get("function")?.as_str()?;
    let target = v.get("target")?.as_str()?;
    let callee = function(report, target)?;
    let mapping = &report["mapping"];
    let calls = calls::Sources::Graph(files, report).locate(site, entry, target);
    let caller = calls.as_ref().and_then(|_| site["caller"].as_str());
    let (primary, spelling, direct_arg, callers) = if let Some(found) = calls {
        (
            Some(found.primary),
            Some(found.spelling),
            found.argument,
            found.callers,
        )
    } else {
        (
            declaration(row(files, entry)?, function(report, entry)?),
            None,
            None,
            vec![],
        )
    };
    let c = row(files, target)?;
    let related =
        span::contract(&c.0, &c.2, local(target), true).or_else(|| declaration(c, callee));
    Some(json!({
        "kind":"counterexample","code":"call-precondition","primary":primary,"related":related,
        "function":entry,"inputs":v["args"],"caller":caller,"target":target,
        "arguments":v["actual"],"parameters":callee["params"],"condition":callee["pre"],
        "spelling":spelling,"elementIndex":v["index"],"directArgument":direct_arg,
        "callback": if caller.is_some() && mapping["target"]==target && mapping["name"].as_str()==caller {mapping["callback"].clone()} else {Value::Null},
        "stack":if caller.is_some(){site["stack"].clone()}else{Value::Null},"callers":callers
    }))
}

fn bad_result(file: &File, decl: &Value, claim: &Value, expected: &Value) -> Option<Value> {
    let id = decl.get("name")?.as_str()?;
    let actual = claim
        .get("actual")
        .unwrap_or(&claim["witness"]["completion"]);
    let result = offset(decl)
        .and_then(|at| returned::completion(&file.1, at, local(id), actual.get("throw").is_some()))
        .and_then(|r| span::range(&file.0, "source", &file.1, r.start, r.end));
    let precise = result.is_some();
    let primary = result.or_else(|| declaration(file, decl));
    let post = span::contract(&file.0, &file.2, local(id), false);
    let args = claim.get("sample").unwrap_or(&claim["witness"]["args"]);
    Some(json!({
        "kind":"counterexample","code":"postcondition","returnedExpression":precise,"function":id,"primary":primary,"related":post,
        "inputs":args,"actual":actual,"expected":expected,"post":decl["post"]
    }))
}

pub(crate) fn graph(report: &mut Value, files: &[File], site: &Value, expected: &Value) {
    let mut errors = vec![];
    if let Some(error) = violation(report, files, site) {
        errors.push(error);
    }
    if let Some(claims) = report["claims"].as_array() {
        for claim in claims {
            if claim["verdict"] == "refuted"
                && let Some(id) = claim["name"].as_str()
                && let Some(decl) = function(report, id)
                && let Some(file) = row(files, id)
                && let Some(error) = bad_result(file, decl, claim, &expected[id])
            {
                let mut error = error;
                if report["mapping"].is_object()
                    && report["entryPoints"][0] == id
                    && let Some(value) = error["expected"].get("return")
                {
                    error["expected"] = json!({"return":[value]});
                }
                if let Some(place) = mapped(file, &report["mapping"], id) {
                    error["primary"] = json!(place);
                    error["returnedExpression"] = json!(true);
                }
                errors.push(error);
            }
        }
    }
    if !errors.is_empty() {
        report["diagnostics"] = Value::Array(errors);
    }
}

// Single-file search can reach an unchecked precondition before it
// proposes a complete proof. This is a location hint for an unknown
// obligation, never a checked counterexample.
fn pending_call(file: &File, claims: &[Value], error: &Value) -> Option<Value> {
    let site = error.get("site")?;
    let (start, target) = error["message"].as_str()?.split_once(" -> ")?;
    let find = |name: &str| claims.iter().find(|c| c["name"] == name);
    let declaration = find(start)?;
    let callee = find(target)?;
    if offset(declaration)? != offset(error)? || declaration["verdict"] != "unknown" {
        return None;
    }
    let found = calls::Sources::Single(file, claims).locate(site, start, target)?;
    let related = span::contract(&file.0, &file.2, target, true);
    Some(
        json!({"location":found.primary,"related":related,"condition":callee["pre"],"target":target,
            "stack":site["stack"],"callers":found.callers}),
    )
}

pub(crate) fn single(report: &mut Value, input: &Snapshot) {
    if report["ok"] == true {
        return;
    }
    let file = (
        input.module.clone(),
        input.source.clone(),
        input.spec.clone(),
    );
    let calls: Vec<_> = report["errors"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|e| {
            if e["code"] != "call-precondition" {
                return None;
            }
            pending_call(&file, report["claims"].as_array()?, e)
        })
        .collect();
    if let Some(errors) = report["errors"].as_array_mut() {
        for (e, call) in errors.iter_mut().zip(calls) {
            if let (Some(error), Some(Value::Object(info))) = (e.as_object_mut(), call) {
                error.extend(info);
            } else if let Some(place) = problem_span(
                &file,
                e["code"].as_str().unwrap_or_default(),
                e["message"].as_str().unwrap_or_default(),
                offset(e),
            ) {
                e["location"] = json!(place);
            }
        }
    }
    let mut issues = vec![];
    if let Some(claims) = report["claims"].as_array() {
        issues.extend(
            claims
                .iter()
                .filter_map(|claim| single_claim::witness(claim, &file)),
        );
    }
    if !issues.is_empty() {
        report["diagnostics"] = Value::Array(issues);
    }
}

pub(crate) fn proposal(d: &Value, graph: &[File]) -> Error {
    let code = d["code"].as_str().unwrap_or("not-proved");
    let message = d["message"].as_str().unwrap_or("no proof proposal");
    let mut error = Error::new(code, message);
    // Parse or scope errors carry an owning module. Never reuse an
    // unqualified offset in the first file of a multi-file package.
    let file = if let Some(name) = d["module"].as_str() {
        graph.iter().find(|r| r.0 == name)
    } else if let [one] = graph {
        Some(one)
    } else {
        row(graph, message)
    };
    if let Some(file) = file {
        error.location = problem_span(file, code, message, offset(d)).map(Box::new);
    }
    error
}
