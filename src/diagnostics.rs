//! Presentation is downstream of proof checking. A diagnostic can never
//! upgrade an unknown result or alter a certificate or an exit status.
#[path = "diagnostic_contract.rs"]
mod contract;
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
pub(crate) use render::Options;
use serde_json::{Value, json};
pub(crate) use span::Span;

type File = (String, String, String);

pub(crate) fn emitted(error: &mut Error, module: &str, source: &str, at: usize, id: Option<&str>) {
    let mut pos = id
        .and_then(|f| span::declaration(module, source, at, local(f)))
        .or_else(|| span::token(module, source, at));
    if let Some(mark) = pos.as_mut() {
        mark.origin = "emitted".into();
    }
    error.location = pos.map(Box::new);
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
    let mut call = None;
    let mut caller = None;
    let mut spelling = None;
    let mut direct_arg = None;
    let mapping = &report["mapping"];
    if site["target"] == target
        && let (Some(owner), Some(at), Some(stack)) = (
            site["caller"].as_str(),
            offset(site),
            site["stack"].as_array(),
        )
        && stack.first().and_then(Value::as_str) == Some(entry)
        && stack.last().and_then(Value::as_str) == Some(owner)
        && stack
            .iter()
            .all(|f| f.as_str().is_some_and(|id| function(report, id).is_some()))
        && let Some(src) = row(files, owner)
        && let Some(place) = span::call(&src.0, &src.1, at).or_else(|| {
            if mapping["target"] == target && position(mapping, "callbackOffset") == Some(at) {
                mapped(src, mapping, owner)
            } else {
                None
            }
        })
    {
        spelling = span::token(&src.0, &src.1, at).and_then(|t| src.1.get(t.offset..t.end_offset));
        if let Some(call_text) = src.1.get(place.offset..place.end_offset)
            && let Some((_, args)) = call_text.split_once('(')
            && let Some(arg) = args.strip_suffix(')').map(str::trim)
            && !arg.is_empty()
            && arg
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '$'))
        {
            direct_arg = Some(arg);
        }
        call = Some(place);
        caller = Some(owner);
    }
    let primary = call.or_else(|| declaration(row(files, entry)?, function(report, entry)?));
    let c = row(files, target)?;
    let related =
        span::contract(&c.0, &c.2, local(target), true).or_else(|| declaration(c, callee));
    Some(json!({
        "kind":"counterexample","code":"call-precondition","primary":primary,"related":related,
        "function":entry,"inputs":v["args"],"caller":caller,"target":target,
        "arguments":v["actual"],"parameters":callee["params"],"condition":callee["pre"],
        "spelling":spelling,"elementIndex":v["index"],"directArgument":direct_arg,
        "callback": if caller.is_some() && mapping["target"]==target && mapping["name"].as_str()==caller {mapping["callback"].clone()} else {Value::Null},
        "stack":if caller.is_some(){site["stack"].clone()}else{Value::Null}
    }))
}

fn bad_result(file: &File, decl: &Value, claim: &Value, expected: &Value) -> Option<Value> {
    let id = decl.get("name")?.as_str()?;
    let result = offset(decl)
        .and_then(|at| returned::expression(&file.1, at, local(id)))
        .and_then(|r| span::range(&file.0, "source", &file.1, r.start, r.end));
    let precise = result.is_some();
    let primary = result.or_else(|| declaration(file, decl));
    let post = span::contract(&file.0, &file.2, local(id), false);
    let args = claim.get("sample").unwrap_or(&claim["witness"]["args"]);
    let actual = claim
        .get("actual")
        .unwrap_or(&claim["witness"]["completion"]);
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

pub(crate) fn single(report: &mut Value, input: &Snapshot) {
    if report["ok"] == true {
        return;
    }
    let file = (
        input.module.clone(),
        input.source.clone(),
        input.spec.clone(),
    );
    if let Some(errors) = report["errors"].as_array_mut() {
        for e in errors {
            if let Some(place) = problem_span(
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
