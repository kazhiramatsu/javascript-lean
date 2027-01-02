//! Read an error from the compiler invocation that checked the trusted proof.
//! Its report is presentation data. No proof verdict, path or source file
//! comes from the supplied script's output.
use super::{Error, Span, span};
use serde::Deserialize;

#[derive(Clone, Copy, Deserialize)]
struct Position {
    line: usize,
    column: usize,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Message {
    file_name: String,
    severity: String,
    is_silent: bool,
    pos: Position,
    end_pos: Option<Position>,
    data: String,
    kind: String,
}

impl Position {
    // Lean uses one-based LF lines after CRLF normalization and zero-based
    // Unicode scalar columns. Work with the bytes of the original proof.
    fn offset(self, source: &str) -> Option<usize> {
        let mut rest = source;
        for _ in 0..self.line.checked_sub(1)? {
            rest = rest.split_once('\n')?.1;
        }
        let base = source.len() - rest.len();
        let line = rest
            .split_once('\n')
            .map_or(rest, |(line, _)| line.strip_suffix('\r').unwrap_or(line));
        let column = line
            .char_indices()
            .map(|(i, _)| i)
            .chain(std::iter::once(line.len()))
            .nth(self.column)?;
        Some(base + column)
    }
}

impl Message {
    fn mark(&self, source: &str) -> Option<Span> {
        if !matches!(
            self.file_name.as_str(),
            "UserProof.lean" | "./UserProof.lean"
        ) {
            return None;
        }
        let end = self.end_pos.unwrap_or(self.pos);
        let start = self.pos.offset(source)?;
        let stop = end.offset(source)?;
        // An absent location is sometimes encoded as an empty range at
        // the start of the file. The #lang line can itself be transformed.
        if (start == 0 && stop == 0) || (self.pos.line == 1 && source.starts_with("#lang ")) {
            return None;
        }
        let mark = span::range("proof", "proof", source, start, stop)?;
        // A lone CR or a JavaScript line separator could disagree with
        // the editor coordinates. In that case leave the error unlocated.
        (mark.line == self.pos.line && mark.end_line == end.line).then_some(mark)
    }

    fn label(&self) -> &'static str {
        let message = self.data.trim_start();
        if self.kind.starts_with("lean.unknownIdentifier")
            || message.starts_with("Unknown identifier")
        {
            "unknown name in the proof"
        } else if self.kind == "Tactic.unsolvedGoals" || message.starts_with("unsolved goals") {
            "this step leaves a claim unproved"
        } else if message.starts_with("don't know how to synthesize placeholder")
            || message.starts_with("declaration has metavariables")
        {
            "fill in the missing proof or contract"
        } else if message.starts_with("Type mismatch")
            || message.starts_with("Application type mismatch")
        {
            "this expression has a different type than the proof requires"
        } else if message.starts_with("unexpected ") {
            "check the proof syntax here"
        } else {
            "Lean could not check this step"
        }
    }
}

pub(crate) fn proof_script(source: &str, output: &str) -> Option<Error> {
    let mut first = None;
    // Reject a mixed stream. A secondary diagnostic should not displace
    // the first error or give an unrelated file a source position.
    for line in output.lines() {
        let msg: Message = serde_json::from_str(line).ok()?;
        if first.is_none() && !msg.is_silent && msg.severity == "error" {
            first = Some(msg);
        }
    }
    let first = first?;
    let mark = first.mark(source)?;
    let mut e = Error::new("flow-proof", first.label());
    e.location = Some(Box::new(mark));
    e.lean_details = Some(first.data.chars().take(2048).collect());
    Some(e)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn package_proof_positions_follow_lean_scalar_columns_in_the_original_bytes() {
        let source = "\u{feff}-- proof\r\n\t/- 😀 -/ missing\r\n";
        let report = json!({
            "fileName":"./UserProof.lean","severity":"error","isSilent":false,
            "pos":{"line":2,"column":9},"endPos":{"line":2,"column":16},
            "kind":"lean.unknownIdentifier._namedError","data":"Unknown identifier missing",
        });
        let err = proof_script(source, &report.to_string()).unwrap();
        let p = err.location.unwrap();
        assert_eq!((p.line, p.column, p.end_column), (2, 11, 18));
        assert_eq!(&source[p.offset..p.end_offset], "missing");
        assert_eq!(p.underline.trim(), "~~~~~~~");
        let mut eof = report.clone();
        eof["pos"] = json!({"line":3,"column":0});
        eof["endPos"] = json!(null);
        let mark = proof_script(source, &eof.to_string())
            .unwrap()
            .location
            .unwrap();
        assert_eq!((mark.offset, mark.end_offset), (source.len(), source.len()));
        assert_eq!((mark.line, mark.column), (3, 1));
        let mut first = report.clone();
        first["pos"] = json!({"line":1,"column":1});
        first["endPos"] = json!({"line":1,"column":3});
        let mark = proof_script(source, &first.to_string())
            .unwrap()
            .location
            .unwrap();
        assert_eq!(&source[mark.offset..mark.end_offset], "--");
        for (key, change) in [
            ("fileName", json!("../UserProof.lean")),
            ("fileName", json!("FlowCheck.lean")),
            ("severity", json!("warning")),
            ("isSilent", json!(true)),
            ("pos", json!({"line":0,"column":1})),
            ("pos", json!({"line":3,"column":0})),
            ("endPos", json!({"line":2,"column":3})),
            ("endPos", json!({"line":2,"column":17})),
        ] {
            let mut bad = report.clone();
            bad[key] = change;
            assert!(proof_script(source, &bad.to_string()).is_none());
        }
        assert!(proof_script(source, &format!("{report}\nextra")).is_none());
        let mut unknown = report.clone();
        unknown["pos"] = json!({"line":1,"column":0});
        unknown["endPos"] = json!(null);
        assert!(proof_script(source, &format!("{unknown}\n{report}")).is_none());
    }
}
