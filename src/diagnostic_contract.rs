//! Locate an existing Lean input diagnostic in the checked snapshot. The
//! offset on a link error belongs to the declaration, never to the JSON.
use super::{File, Span, returned, span};
use serde_json::value::RawValue;
use std::collections::{BTreeMap, BTreeSet};

type Fields<'a> = BTreeMap<String, &'a RawValue>;

fn unique<T>(mut items: impl Iterator<Item = T>) -> Option<T> {
    let first = items.next()?;
    items.next().is_none().then_some(first)
}

fn fields(raw: &RawValue) -> Option<Fields<'_>> {
    serde_json::from_str(raw.get()).ok()
}

fn word(raw: &RawValue) -> Option<String> {
    serde_json::from_str(raw.get()).ok()
}

fn mark(file: &File, raw: &str) -> Option<Span> {
    // raw must be borrowed from this exact snapshot. Equal strings in
    // different clauses need not refer to the same parameter or function.
    let start = (raw.as_ptr() as usize).checked_sub(file.2.as_ptr() as usize)?;
    let end = start.checked_add(raw.len())?;
    if file.2.get(start..end)? != raw {
        return None;
    }
    span::range(&file.0, "contract", &file.2, start, end)
}

// Preserve the original spelling, including escaped quotes. This is only
// for token locations. Lean supplies the error class and the offending key.
fn tokens(mut input: &str) -> impl Iterator<Item = &str> {
    std::iter::from_fn(move || {
        input = input.trim_start_matches([' ', '\t', '\n', '\r']);
        let first = input.chars().next()?;
        let size = if first == '"' {
            let mut chars = input.char_indices().skip(1);
            loop {
                match chars.next() {
                    Some((i, '"')) => break i + 1,
                    Some((_, '\\')) => {
                        chars.next();
                    }
                    None => break input.len(),
                    _ => {}
                }
            }
        } else if first.is_ascii_alphanumeric() || first == '-' {
            input
                .find(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '-' | '+' | '.'))
                .unwrap_or(input.len())
        } else {
            first.len_utf8()
        };
        let (token, rest) = input.split_at(size);
        input = rest;
        Some(token)
    })
}

fn duplicate<'a>(input: &'a str, key: &str) -> Option<&'a str> {
    let mut seen = Vec::new();
    let mut tokens = tokens(input).peekable();
    while let Some(t) = tokens.next() {
        match t {
            "{" => seen.push(false),
            "}" => {
                seen.pop()?;
            }
            _ if t.starts_with('"')
                && tokens.peek() == Some(&":")
                && serde_json::from_str::<String>(t).ok()? == key =>
            {
                let used = seen.last_mut()?;
                if *used {
                    return Some(t);
                }
                *used = true;
            }
            _ => {}
        }
    }
    None
}

// Lean rejects JSON numbers, null and non-ASCII strings even when they
// parse as standard JSON. For broken punctuation use the JSON reader's
// one-based byte column. EOF and depth limits have no offending token.
fn syntax<'a>(input: &'a str, message: &str) -> Option<&'a str> {
    match message {
        "invalid JSON string"
        | "invalid Unicode escape"
        | "invalid or non-ASCII JSON escape"
        | "expected ASCII"
        | "unterminated JSON string" => tokens(input).find(|s| {
            s.starts_with('"') && !serde_json::from_str::<String>(s).is_ok_and(|v| v.is_ascii())
        }),
        "expected colon"
        | "expected JSON key"
        | "expected JSON object separator"
        | "expected JSON array separator"
        | "expected an object, array, string or boolean"
        | "trailing JSON input" => {
            let bare = if message == "expected an object, array, string or boolean" {
                tokens(input).find(|s| {
                    *s == "null" || s.starts_with('-') || s.as_bytes()[0].is_ascii_digit()
                })
            } else {
                None
            };
            let Err(err) = serde_json::from_str::<serde_json::Value>(input) else {
                return bare;
            };
            if err.is_eof() || err.line() == 0 {
                return None;
            }
            let line = input.split('\n').nth(err.line() - 1)?;
            let tail = line.get(err.column().checked_sub(1)?..)?;
            // A number or null may precede a later standard JSON error.
            if let Some(raw) = bare
                && raw.as_ptr() <= tail.as_ptr()
            {
                return Some(raw);
            }
            let c = tail.chars().next()?;
            if matches!(c, '[' | '{') {
                // The standard reader's depth limit is not a Lean error.
                return None;
            }
            (!c.is_whitespace()).then(|| &tail[..c.len_utf8()])
        }
        _ => None,
    }
}

fn entries<'a>(root: &Fields<'a>) -> Option<Vec<Fields<'a>>> {
    let list: Vec<&RawValue> = serde_json::from_str(root.get("functions")?.get()).ok()?;
    list.into_iter().map(fields).collect()
}

fn function<'a>(file: &File, name: &'a str) -> Option<&'a str> {
    match name.split_once("::") {
        Some((module, local)) => (module == file.0).then_some(local),
        None => Some(name),
    }
}

// Only skip ["text", ...] in a values result expression. In a predicate
// the reader checks the reference before it checks the operator name.
fn value_parts<'a>(post: &'a RawValue, scopes: &mut Vec<&'a str>) -> Option<()> {
    let mut work = vec![(post, 64u8)];
    while let Some((raw, depth)) = work.pop() {
        let next = depth.checked_sub(1)?;
        if let Some(item) = fields(raw) {
            if let Some(&value) = item.get("return") {
                work.push((value, next));
            } else if let Some(&choice) = item.get("if") {
                let [test, yes, no]: [&RawValue; 3] = serde_json::from_str(choice.get()).ok()?;
                scopes.push(test.get());
                work.extend([(yes, next), (no, next)]);
            }
        } else if let Ok(args) = serde_json::from_str::<Vec<&RawValue>>(raw.get()) {
            match args.as_slice() {
                [op, _] if word(op).as_deref() == Some("text") => {}
                [op, test, yes, no] if word(op).as_deref() == Some("if") => {
                    scopes.push(test.get());
                    work.extend([(*yes, next), (*no, next)]);
                }
                _ => scopes.push(raw.get()),
            }
        } else {
            scopes.push(raw.get());
        }
    }
    Some(())
}

// BigInt reports the name after one '$'. Values reports the actual
// operand, even for a malformed reference. Never match a known binding
// in a different function.
fn unbound<'a>(root: &Fields<'a>, message: &str) -> Option<&'a str> {
    let schema = word(root.get("schema")?)?;
    let values = schema == "js-lean.values/1";
    let needle = if values {
        message.to_owned()
    } else {
        format!("${message}")
    };
    let mut scopes = vec![];
    if schema == "js-lean.map-contract/1" {
        if message != "element" {
            scopes.push(root.get("post")?.get());
        }
    } else {
        for item in entries(root)? {
            let args = fields(item.get("args")?)?;
            if !needle
                .strip_prefix('$')
                .is_some_and(|s| args.contains_key(s))
            {
                scopes.push(item.get("pre")?.get());
                if values {
                    value_parts(item.get("post")?, &mut scopes)?;
                } else {
                    scopes.push(item.get("post")?.get());
                }
            }
        }
    }
    let mut found = None;
    for scope in scopes {
        let mut tokens = tokens(scope).peekable();
        while let Some(t) = tokens.next() {
            if t.starts_with('"')
                && tokens.peek() != Some(&":")
                && serde_json::from_str::<String>(t).ok()? == needle
                && found.replace(t).is_some()
            {
                return None;
            }
        }
    }
    found
}

fn invalid<'a>(root: &Fields<'a>, message: &str) -> Option<&'a str> {
    let top = match message {
        "unknown contract schema"
        | "unknown value contract schema"
        | "expected js-lean.descent/1" => "schema",
        "expected strict-module" => "mode",
        "expected functions array"
        | "expected a functions array"
        | "expected exactly one function" => "functions",
        _ => "",
    };
    if !top.is_empty() {
        return Some(root.get(top)?.get());
    }

    let field = [
        "expected string at ",
        "expected a string at ",
        "expected an unsigned decimal BigInt at ",
        "expected a signed decimal BigInt at ",
    ]
    .into_iter()
    .find_map(|p| message.strip_prefix(p));
    if let Some(key @ ("schema" | "mode" | "module")) = field {
        return Some(root.get(key)?.get());
    }
    let entries = entries(root)?;
    if field == Some("name") {
        return unique(
            entries
                .iter()
                .filter_map(|e| e.get("name"))
                .filter(|n| word(n).is_none()),
        )
        .map(|r| r.get());
    }
    if message == "unknown operation" {
        let mut bad = None;
        for item in entries {
            for clause in ["pre", "post"] {
                let mut scan = tokens(item.get(clause)?.get()).peekable();
                while let Some(token) = scan.next() {
                    if token == "["
                        && let Some(op) = scan.peek().copied()
                        && let Ok(name) = serde_json::from_str::<String>(op)
                        && !matches!(
                            name.as_str(),
                            "if" | "ne" | "add" | "sub" | "mul" | "truncDiv"
                        )
                        && bad.replace(op).is_some()
                    {
                        return None;
                    }
                }
            }
        }
        return bad;
    }
    if message == "unknown argument type" {
        let values = word(root.get("schema")?)? == "js-lean.values/1";
        let mut invalid = None;
        for item in entries {
            for ty in fields(item.get("args")?)?.into_values() {
                let valid = match word(ty).as_deref() {
                    Some("bigint" | "boolean") => true,
                    Some(
                        "string" | "number" | "primitive" | "bigint?" | "boolean?" | "string?"
                        | "number?",
                    ) => values,
                    _ => false,
                };
                if !valid && invalid.replace(ty.get()).is_some() {
                    return None;
                }
            }
        }
        return invalid;
    }
    // Messages without a function name cannot distinguish two entries.
    let [entry] = entries.as_slice() else {
        return None;
    };
    let part = match message {
        "invalid function name" => "name",
        "expected exactly one argument"
        | "expected argument object"
        | "invalid argument name"
        | "expected a bigint argument" => "args",
        "pre must be boolean" | "expected exactly the fields base, stride" => "pre",
        "expected exactly return or throw RangeError"
        | "expected a single completion"
        | "expected TypeError"
        | "expected error name"
        | "unknown completion"
        | "expected exactly the fields square, linear, constant, scale" => "post",
        _ => "",
    };
    if !part.is_empty() {
        return Some(entry.get(part)?.get());
    }
    let key = match message {
        "expected a positive stride" => "stride",
        "expected a nonzero scale" => "scale",
        _ => field?,
    };
    let part = match key {
        "base" | "stride" => "pre",
        "square" | "linear" | "constant" | "scale" => "post",
        _ => return None,
    };
    Some(fields(entry.get(part)?)?.get(key)?.get())
}

fn locate(file: &File, code: &str, message: &str, at: Option<usize>) -> Option<Span> {
    let spec = &file.2;
    if code == "duplicate-key" {
        return mark(file, duplicate(spec, message)?);
    }
    if code == "invalid-contract"
        && let Some(token) = syntax(spec, message)
    {
        return mark(file, token);
    }
    if code == "missing-contract" {
        let name = function(file, message)?;
        let pos = at?;
        returned::expression(&file.1, pos, name)?;
        return span::declaration(&file.0, &file.1, pos, name);
    }
    let root: Fields<'_> = serde_json::from_str(spec).ok()?;
    let raw = match code {
        "invalid-contract" => invalid(&root, message)?,
        "module-mismatch" => {
            let module = root.get("module")?;
            (word(module)? != file.0).then_some(module.get())?
        }
        "unbound-argument" => unbound(&root, message)?,
        "duplicate-contract" => {
            let mut seen = BTreeSet::new();
            let mut repeated = None;
            for entry in entries(&root)? {
                let name = entry.get("name")?;
                if !seen.insert(word(name)?) && repeated.replace(name.get()).is_some() {
                    return None;
                }
            }
            repeated?
        }
        "argument-mismatch" => {
            // The message may name a parameter instead of the function.
            let pos = at?;
            let entry = unique(entries(&root)?.into_iter().filter(|e| {
                e.get("name")
                    .and_then(|v| word(v))
                    .is_some_and(|name| span::declaration(&file.0, &file.1, pos, &name).is_some())
            }))?;
            let name = word(entry.get("name")?)?;
            returned::expression(&file.1, pos, &name)?;
            entry.get("args")?.get()
        }
        "precondition-mismatch" => unique(entries(&root)?.into_iter())?.get("pre")?.get(),
        "open-precondition" | "empty-precondition" | "no-pre-witness" | "undefined-pre"
        | "undefined-post" => {
            let name = function(file, message)?;
            if code == "open-precondition"
                && root.get("schema").and_then(|s| word(s)).as_deref()
                    == Some("js-lean.map-contract/1")
            {
                (word(root.get("function")?)? == name).then_some(root.get("pre")?.get())?
            } else {
                return span::contract(&file.0, spec, name, code != "undefined-post");
            }
        }
        _ => return None,
    };
    mark(file, raw)
}

/// None delegates a JS diagnostic. Some(None) suppresses a misleading
/// fallback to an unrelated source token when the contract site is unclear.
pub(super) fn contract_problem(
    file: &File,
    code: &str,
    message: &str,
    at: Option<usize>,
) -> Option<Option<Span>> {
    match code {
        "invalid-contract"
        | "module-mismatch"
        | "duplicate-key"
        | "duplicate-contract"
        | "unbound-argument"
        | "missing-contract"
        | "argument-mismatch"
        | "extra-contract"
        | "unexpected-contract"
        | "precondition-mismatch"
        | "open-precondition"
        | "empty-precondition"
        | "no-pre-witness"
        | "undefined-pre"
        | "undefined-post" => Some(locate(file, code, message, at)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{File, Span, contract_problem};

    fn example(spec: &str) -> File {
        (
            "math.js".into(),
            "function first(y){return y;}\r\nexport function f(x){return x;}".into(),
            spec.into(),
        )
    }

    fn target(file: &File, code: &str, msg: &str, at: Option<usize>) -> Span {
        contract_problem(file, code, msg, at)
            .flatten()
            .unwrap_or_else(|| panic!("no range for {code} {msg:?} at {at:?}"))
    }

    fn highlighted<'a>(file: &'a File, code: &str, msg: &str) -> &'a str {
        let span = target(file, code, msg, Some(0));
        assert_eq!(span.origin, "contract");
        &file.2[span.offset..span.end_offset]
    }

    #[test]
    fn package_contract_skips_source_fallback_even_for_ambiguous_errors() {
        let f = example(
            r#"{"schema":"js-lean.contract/1","functions":[
          {"name":"f","args":{"x":"bigint"},"pre":true,"post":{"return":["add","$z","$z"]}}]}"#,
        );
        for (code, msg) in [
            ("unbound-argument", "z"),
            ("invalid-contract", "unknown formula"),
            ("extra-contract", "undeclared function in contract"),
            ("missing-contract", "f"),
        ] {
            assert!(matches!(
                contract_problem(&f, code, msg, Some(0)),
                Some(None)
            ));
        }
        assert!(
            contract_problem(&f, "unsupported-syntax", "expected a declaration", Some(0)).is_none()
        );
    }

    #[test]
    fn package_contract_reports_the_actual_json_token() {
        let f = example("{\r\n  \"schema\": \"other\",\r\n  \"module\": \"other\"}");
        let mark = target(&f, "module-mismatch", "wrong module name", None);
        assert_eq!(mark.origin, "contract");
        assert_eq!(mark.line, 3);
        assert_eq!(mark.offset, f.2.rfind("\"other\"").unwrap());
        let f = example(r#"{"a":{"name":"x"},"b":{"name":"\"","n\u0061me":"y"}}"#);
        assert_eq!(highlighted(&f, "duplicate-key", "name"), r#""n\u0061me""#);
        let f = example("{\r\n \"functions\": [true, ]}");
        assert_eq!(
            highlighted(
                &f,
                "invalid-contract",
                "expected an object, array, string or boolean"
            ),
            "]"
        );
        for spec in [r#"{"schema":"12","pre":12}"#, r#"{"pre":12,}"#] {
            let f = example(spec);
            assert_eq!(
                highlighted(
                    &f,
                    "invalid-contract",
                    "expected an object, array, string or boolean"
                ),
                "12"
            );
        }
        let f = example(r#"{"x":"\u00ef"}"#);
        assert_eq!(
            highlighted(&f, "invalid-contract", "expected ASCII"),
            r#""\u00ef""#
        );
    }

    #[test]
    fn package_contract_binds_references_by_profile_and_scope() {
        let f = example(
            r#"{"schema":"js-lean.contract/1","functions":[
          {"name":"first","args":{"y":"bigint"},"pre":true,"post":{"return":"$y"}},
          {"name":"f","args":{"x":"bigint"},"pre":true,"post":{"return":["pow","\u0024y","1n"]}}]}"#,
        );
        assert_eq!(highlighted(&f, "unbound-argument", "y"), r#""\u0024y""#);
        assert_eq!(
            highlighted(&f, "invalid-contract", "unknown operation"),
            r#""pow""#
        );
        let f = example(
            r#"{"schema":"js-lean.values/1","functions":[
          {"name":"f","args":{"x":"string"},"pre":true,"post":{"return":["if",true,["text","$y"],"$y"]}}]}"#,
        );
        let pos = target(&f, "unbound-argument", "$y", None);
        assert_eq!(pos.offset, f.2.rfind("\"$y\"").unwrap());
        let f = example(
            r#"{"schema":"js-lean.values/1","functions":[
            {"name":"f","args":{"x":"string"},"pre":["text","$y"],"post":{"return":["text","$y"]}}]}"#,
        );
        let pos = target(&f, "unbound-argument", "$y", None);
        assert_eq!(pos.offset, f.2.find("\"$y\"").unwrap());
    }

    #[test]
    fn package_contract_uses_the_declaration_only_for_known_names() {
        let mut f = example(r#"{"functions":[]}"#);
        let at = f.1.find("export");
        let name = target(&f, "missing-contract", "f", at);
        assert_eq!(name.origin, "source");
        assert_eq!(&f.1[name.offset..name.end_offset], "f");
        assert!(matches!(
            contract_problem(&f, "missing-contract", "x", f.1.rfind('x')),
            Some(None)
        ));
        f.2 = r#"{"functions":[{"name":"first","args":{"y":"bigint"},"pre":true,"post":{"return":"$y"}},
             {"name":"f","args":{"z":"bigint"},"pre":false,"post":{"return":"$z"}}]}"#.into();
        let args = target(&f, "argument-mismatch", "x", at);
        assert_eq!(&f.2[args.offset..args.end_offset], r#"{"z":"bigint"}"#);
        assert_eq!(highlighted(&f, "open-precondition", "math.js::f"), "false");
        f.2.insert_str(1, r#""schema":"js-lean.contract/1","#);
        assert_eq!(highlighted(&f, "open-precondition", "math.js::f"), "false");
        assert!(matches!(
            contract_problem(&f, "open-precondition", "other.js::f", at),
            Some(None)
        ));
    }

    #[test]
    fn package_contract_supports_descent_and_map_paths() {
        let f = example(
            r#"{"schema":"js-lean.descent/1","functions":[
            {"name":"f","pre":{"base":"0n","stride":"1n"},"post":{"scale":"0n"}}]}"#,
        );
        let mark = target(&f, "invalid-contract", "expected a nonzero scale", Some(0));
        assert_eq!(mark.offset, f.2.rfind("\"0n\"").unwrap());
        let f = example(r#"{"schema":"js-lean.map-contract/1","function":"f","pre":false}"#);
        assert_eq!(highlighted(&f, "open-precondition", "f"), "false");
    }
}
