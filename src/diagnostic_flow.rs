//! Reader errors and checked counterexamples have different evidence.
//! An executed entry need not identify the offending instruction.
use super::{Error, Snapshot, Span, span};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct ParseSite {
    file_index: usize,
    code: String,
    message: String,
    offset: usize,
}

// Only the embedded reader emits this record. A missing position,
// unrelated failure or unusable byte index leaves the original error alone.
pub(crate) fn flow_parse(entry: &Snapshot, others: &[Snapshot], receipt: &str) -> Option<Error> {
    let site: ParseSite = serde_json::from_str(receipt.trim_end().strip_prefix("site ")?).ok()?;
    if !matches!(
        site.code.as_str(),
        "flow-syntax"
            | "flow-comment"
            | "flow-string"
            | "flow-private"
            | "flow-token"
            | "flow-number"
            | "flow-limit"
    ) || site.message.is_empty()
        || !site.message.bytes().all(|b| (32..=126).contains(&b))
    {
        return None;
    }
    let file = std::iter::once(entry).chain(others).nth(site.file_index)?;
    let at_end = site.offset == file.source.len();
    if at_end && site.code != "flow-comment" {
        return None;
    }
    let mark = span::token(&file.module, &file.source, site.offset)?;
    let mut error = Error::new(&site.code, site.message);
    error.location = Some(Box::new(mark));
    Some(error)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Site {
    file_index: usize,
    name: String,
    declaration_offset: usize,
    name_offset: usize,
    return_offset: Option<usize>,
    return_end_offset: Option<usize>,
}

fn locate(
    entry: &Snapshot,
    others: &[Snapshot],
    reason: &str,
    receipt: &str,
) -> Option<(Span, String, bool)> {
    let site: Site = serde_json::from_str(receipt.trim_end().strip_prefix("site ")?).ok()?;
    let file = if site.file_index == 0 {
        entry
    } else {
        others.get(site.file_index - 1)?
    };
    let text = &file.source;
    if site.name.is_empty()
        || !text
            .get(site.declaration_offset..site.name_offset)?
            .starts_with("function")
    {
        return None;
    }
    let name = span::token(&file.module, text, site.name_offset)?;
    if text.get(name.offset..name.end_offset)? != site.name {
        return None;
    }
    if reason == "postcondition"
        && let (Some(start), Some(end)) = (site.return_offset, site.return_end_offset)
        && name.end_offset < start
        && start < end
        && let Some(mark) = span::range(&file.module, "source", text, start, end)
    {
        return Some((mark, site.name, true));
    }
    Some((name, site.name, false))
}

pub(crate) fn flow(
    entry: &Snapshot,
    dependencies: &[Snapshot],
    slot: u32,
    reason: &str,
    receipt: Option<&str>,
) -> Value {
    let mark = receipt.and_then(|s| locate(entry, dependencies, reason, s));
    let mut d = json!({
        "kind":"counterexample", "code":format!("flow-{reason}"), "entry":slot,
    });
    if let Some((site, name, expression)) = mark {
        d["primary"] = json!(site);
        d["function"] = json!(name);
        d["returnExpression"] = json!(expression);
    }
    d
}

#[cfg(test)]
mod tests {
    use super::*;

    fn input(module: &str) -> Snapshot {
        Snapshot {
            module: module.to_owned(),
            source: "export function m(x) { return x; }".into(),
            paths: None,
            spec: String::new(),
        }
    }

    #[test]
    fn package_flow_parser_rejects_invalid_or_unbound_positions() {
        let mut main = input("entry.mjs");
        main.source = "💭 @".to_owned();
        let receipt = |i, offset, code: &str| {
            format!(
                "site {}",
                json!({
                    "fileIndex":i,"offset":offset,"code":code,"message":"unsupported character"
                })
            )
        };
        let actual = flow_parse(&main, &[], &receipt(0, 0, "flow-token")).unwrap();
        let at = actual.location.unwrap();
        assert_eq!(at.end_offset, 4);
        assert_eq!(at.end_column, 3);
        for invalid in [
            receipt(0, 1, "flow-token"),
            receipt(0, 7, "flow-syntax"),
            receipt(0, 6, "flow-token"),
            receipt(0, 0, "tool-failure"),
            receipt(1, 0, "flow-token"),
            "site null".to_owned(),
            "site {}\nsite {}".to_owned(),
        ] {
            assert!(flow_parse(&main, &[], &invalid).is_none());
        }
    }

    #[test]
    fn package_flow_marks_only_the_confirmed_module_and_witness_role() {
        let entry = input("main.mjs");
        let other = [input("lib.mjs")];
        let location = r#"site {"fileIndex":1,"declarationOffset":7,"nameOffset":16,"name":"m","returnOffset":30,"returnEndOffset":31}"#;
        let note = flow(&entry, &other, 2, "postcondition", Some(location));
        assert_eq!(note["primary"]["file"], "lib.mjs");
        assert_eq!(note["primary"]["column"], 31);
        assert_eq!(note["primary"]["endColumn"], 32);
        assert_eq!(note["returnExpression"], true);
        for reason in ["precondition", "divergence"] {
            let issue = flow(&entry, &other, 2, reason, Some(location));
            assert_eq!(issue["primary"]["column"], 17);
            assert_eq!(issue["returnExpression"], false);
        }
        for missing in [
            None,
            Some("site null"),
            Some(location),
            Some("extra\nsite null"),
        ] {
            let issue = flow(&entry, &[], 2, "postcondition", missing);
            assert_eq!(issue["kind"], "counterexample");
            assert_eq!(issue["entry"], 2);
            assert!(issue.get("primary").is_none());
        }
        let altered = location.replace("\"m\"", "\"n\"");
        let issue = flow(&entry, &other, 2, "postcondition", Some(&altered));
        assert!(issue.get("primary").is_none());
    }
}
