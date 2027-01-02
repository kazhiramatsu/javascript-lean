//! Coordinates are computed from the source snapshot used by the proof.
//! No diagnostic opens a path supplied by a certificate.
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use unicode_width::UnicodeWidthStr;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Span {
    pub file: String,
    pub module: String,
    pub origin: String,
    pub offset: usize,
    pub end_offset: usize,
    pub line: usize,
    pub column: usize,
    pub end_line: usize,
    pub end_column: usize,
    pub source_line: String,
    pub underline: String,
}

// Protect terminals and log viewers from terminal escape codes and
// bidirectional controls in a file name, comment or diagnostic.
pub(super) fn safe(s: &str) -> String {
    let mut text = String::new();
    for c in s.chars() {
        if c.is_control()
            || matches!(c,'\u{061c}'|'\u{200e}'..='\u{200f}'|'\u{2028}'..='\u{202e}'|'\u{2066}'..='\u{2069}')
        {
            text.extend(c.escape_default());
        } else {
            text.push(c);
        }
    }
    text
}

fn width(s: &str) -> usize {
    UnicodeWidthStr::width(s)
}

fn expanded(s: &str) -> String {
    let mut result = String::new();
    let mut col = 0;
    for part in s.split_inclusive('\t') {
        let text = safe(part.trim_end_matches('\t'));
        col += width(&text);
        result.push_str(&text);
        if part.ends_with('\t') {
            let spaces = 4 - col % 4;
            result.push_str(&" ".repeat(spaces));
            col += spaces;
        }
    }
    result
}

fn line_at(text: &str, at: usize) -> (usize, usize, usize) {
    let mut start = 0;
    let mut line = 1;
    let mut input = text.char_indices().peekable();
    while let Some((index, c)) = input.next() {
        if !matches!(c, '\r' | '\n' | '\u{2028}' | '\u{2029}') {
            continue;
        }
        let mut next = index + c.len_utf8();
        if c == '\r' && input.next_if(|&(_, v)| v == '\n').is_some() {
            next += 1;
        }
        if next > at {
            return (line, start, index);
        }
        line += 1;
        start = next;
    }
    (line, start, text.len())
}

// start and end are byte offsets in the expanded line. Individual scalar
// widths are only a bound for choosing nearby context. A sequence such as
// an emoji joined with ZWJ can occupy fewer cells than its components.
fn crop(text: &str, start: usize, end: usize) -> (String, String) {
    let mut from = 0;
    if width(&text[..start]) > 60 {
        let mut cells = 0;
        for (pos, ch) in text[..start].char_indices().rev() {
            cells += unicode_width::UnicodeWidthChar::width(ch).unwrap_or(0);
            if cells > 60 {
                from = pos + ch.len_utf8();
                break;
            }
        }
    }
    let before = width(&text[from..start]);
    let mut to = text.len();
    if width(&text[from..]) > 128 {
        let mut cells = before;
        for (pos, ch) in text[start..].char_indices() {
            cells += unicode_width::UnicodeWidthChar::width(ch).unwrap_or(0);
            if cells > 128 {
                to = start + pos;
                break;
            }
        }
    }
    let lead = if from > 0 { "…" } else { "" };
    let tail = if to < text.len() { "…" } else { "" };
    let shown = format!("{lead}{}{tail}", &text[from..to]);
    let pad = width(lead) + before;
    let mark = width(&text[from..end.min(to)])
        .saturating_sub(before)
        .max(1);
    (shown, format!("{}{}", " ".repeat(pad), "~".repeat(mark)))
}

pub(super) fn range(
    module: &str,
    origin: &str,
    source: &str,
    offset: usize,
    end: usize,
) -> Option<Span> {
    source.get(offset..end)?;
    let (line, base, stop) = line_at(source, offset);
    let (end_line, last, end_stop) = line_at(source, end);
    let start = offset.min(stop);
    let prefix = &source[base..start];
    let first = expanded(prefix).len();
    let last_byte = expanded(&source[base..end.min(stop)]).len();
    let (source_line, underline) = crop(&expanded(&source[base..stop]), first, last_byte);
    Some(Span {
        file: if origin == "contract" {
            format!("{module}.contract.json")
        } else {
            module.into()
        },
        module: module.into(),
        origin: origin.into(),
        offset,
        end_offset: end,
        // One-based UTF-16 columns for editors. Underlines use display cells.
        line,
        column: prefix.encode_utf16().count() + 1,
        end_line,
        end_column: source[last..end.min(end_stop)].encode_utf16().count() + 1,
        source_line,
        underline,
    })
}

fn id(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$'
}
fn word_end(text: &str, offset: usize) -> Option<usize> {
    let rest = text.get(offset..)?;
    let size = rest.find(|c| !id(c)).unwrap_or(rest.len());
    Some(
        offset
            + if size == 0 {
                rest.chars().next().map_or(0, char::len_utf8)
            } else {
                size
            },
    )
}

pub(super) fn token(file: &str, source: &str, offset: usize) -> Option<Span> {
    range(file, "source", source, offset, word_end(source, offset)?)
}

// The accepted source grammar has no strings in expressions. Skip
// double-slash comments so punctuation inside them cannot close a call.
fn skip(text: &str, mut at: usize) -> Option<usize> {
    loop {
        let rest = text.get(at..)?.trim_start_matches([' ', '\t', '\n', '\r']);
        at = text.len() - rest.len();
        if !rest.starts_with("//") {
            return Some(at);
        }
        at += rest.find(['\n', '\r'])?;
    }
}

pub(super) fn call(file: &str, text: &str, at: usize) -> Option<Span> {
    if !text.get(at..)?.starts_with(id) {
        return None;
    }
    let mut next = skip(text, word_end(text, at)?)?;
    if !text[next..].starts_with('(') {
        return None;
    }
    let mut depth = 0usize;
    while next < text.len() {
        next = skip(text, next)?;
        let c = text[next..].chars().next()?;
        next += c.len_utf8();
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return range(file, "source", text, at, next);
                }
            }
            ';' | '{' | '}' => return None,
            _ => {}
        }
    }
    None
}

/// The checked map profile has a single receiver and callback, with
/// offsets independently checked against the graph and imported binding.
pub(super) fn mapping(file: &str, text: &str, receiver: usize, callback: usize) -> Option<Span> {
    let dot = skip(text, word_end(text, receiver)?)?;
    let method = skip(text, dot.checked_add(1)?)?;
    if text.as_bytes().get(dot) != Some(&b'.')
        || text.get(method..word_end(text, method)?)? != "map"
    {
        return None;
    }
    let left = skip(text, method + 3)?;
    if text.as_bytes().get(left) != Some(&b'(') || skip(text, left + 1)? != callback {
        return None;
    }
    let end = skip(text, word_end(text, callback)?)?;
    if text.as_bytes().get(end) != Some(&b')') {
        return None;
    }
    range(file, "source", text, receiver, end + 1)
}

pub(super) fn declaration(file: &str, src: &str, offset: usize, name: &str) -> Option<Span> {
    let mut at = offset;
    for _ in 0..3 {
        at = skip(src, at)?;
        let end = word_end(src, at)?;
        match &src[at..end] {
            x if x == name => return range(file, "source", src, at, end),
            "export" | "function" | "const" | "var" => at = end,
            _ => break,
        }
    }
    None
}

#[derive(Deserialize)]
struct FunctionSpec<'a> {
    name: String,
    #[serde(borrow)]
    pre: &'a RawValue,
    #[serde(borrow)]
    post: &'a RawValue,
}
#[derive(Deserialize)]
struct Contract<'a> {
    #[serde(borrow)]
    functions: Vec<FunctionSpec<'a>>,
}

pub(super) fn contract(module: &str, spec: &str, name: &str, pre: bool) -> Option<Span> {
    #[derive(Deserialize)]
    struct Mapped<'a> {
        schema: String,
        function: String,
        #[serde(borrow)]
        pre: &'a RawValue,
        #[serde(borrow)]
        post: &'a RawValue,
    }
    if let Ok(m) = serde_json::from_str::<Mapped<'_>>(spec)
        && m.schema == "js-lean.map-contract/1"
        && m.function == name
    {
        let clause = if pre { m.pre } else { m.post };
        let start = (clause.get().as_ptr() as usize).checked_sub(spec.as_ptr() as usize)?;
        return range(
            module,
            "contract",
            spec,
            start,
            start.checked_add(clause.get().len())?,
        );
    }
    let file: Contract<'_> = serde_json::from_str(spec).ok()?;
    let mut matches = file.functions.into_iter().filter(|f| f.name == name);
    let f = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    let text = if pre { f.pre } else { f.post }.get();
    // RawValue borrows the original input, so repeated equal formulas
    // in separate declarations are never located by a substring search.
    let start = (text.as_ptr() as usize).checked_sub(spec.as_ptr() as usize)?;
    let end = start.checked_add(text.len())?;
    if spec.get(start..end)? != text {
        return None;
    }
    range(module, "contract", spec, start, end)
}
