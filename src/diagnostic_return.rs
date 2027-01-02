//! Display ranges for the ESM fragments in PackageArrow and ValueSource.
//! Only walk the prefix up to the given declaration. Never search for a
//! name or a return statement in the remainder of the module.
use std::collections::BTreeSet;
use std::ops::Range;

fn part(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'_' | b'$')
}

fn decimal(ds: &str) -> bool {
    !ds.is_empty() && (!ds.starts_with('0') || ds == "0") && ds.bytes().all(|b| b.is_ascii_digit())
}

fn identifier(token: &str) -> bool {
    const RESERVED: &str = "arguments eval await yield let static implements interface package \
        private protected public enum break case catch class const continue debugger default \
        delete do else export extends false finally for function if import in instanceof new \
        null return super switch this throw true try typeof var void while with";

    token
        .bytes()
        .next()
        .is_some_and(|b| part(b) && !b.is_ascii_digit())
        && !RESERVED.split_ascii_whitespace().any(|word| word == token)
}

#[derive(Clone, Copy)]
struct Reader<'a> {
    source: &'a str,
    // PackageEmitted masks line comments. ValueSource has no comments.
    comments: bool,
    // Always the end of the last consumed token, before any trailing trivia.
    pos: usize,
}

impl<'a> Reader<'a> {
    fn start(&self) -> Option<usize> {
        let mut rest = self.source.get(self.pos..)?;
        loop {
            rest = rest.trim_start_matches([' ', '\t', '\r', '\n']);
            if !self.comments || !rest.starts_with("//") {
                return Some(self.source.len() - rest.len());
            }
            rest = &rest[rest.find(['\r', '\n'])?..];
        }
    }

    fn same_line(&self) -> Option<()> {
        let gap = self.source.get(self.pos..self.start()?)?;
        (!gap.contains(['\r', '\n'])).then_some(())
    }

    fn take(&mut self) -> Option<&'a str> {
        let start = self.start()?;
        let rest = self.source.get(start..)?;
        let len = match rest.as_bytes() {
            [c, ..] if part(*c) => rest.bytes().take_while(|&c| part(c)).count(),
            [b'=' | b'!', b'=', b'=', ..] => 3,
            [b'=' | b'!', b'=', ..]
            | [b'?', b'?' | b'.', ..]
            | [b'=', b'>', ..]
            | [b'&', b'&', ..]
            | [b'|', b'|', ..] => 2,
            [b'-', b'-', ..] | [b'+', b'+', ..] | [b'*', b'*', ..] | [b'/', b'*', ..] => {
                return None;
            }
            [c, ..] if b"(){}[];,?:=+-*/.!>'\"".contains(c) => 1,
            _ => return None,
        };
        self.pos = start + len;
        rest.get(..len)
    }

    fn eat(&mut self, text: &str) -> bool {
        let mut next = *self;
        if next.take() != Some(text) {
            return false;
        }
        *self = next;
        true
    }

    fn need(&mut self, text: &str) -> Option<()> {
        self.eat(text).then_some(())
    }

    fn name(&mut self) -> Option<&'a str> {
        self.take().filter(|s| identifier(s))
    }

    // Module specifiers are the only strings in this grammar. Resolution and
    // package membership were checked by the linked reader.
    fn imports(&mut self, names: &mut BTreeSet<&'a str>) -> Option<()> {
        while self.eat("import") {
            self.need("{")?;
            loop {
                let id = self.name()?;
                let alias = if self.eat("as") { self.name()? } else { id };
                names.insert(alias).then_some(())?;
                if !self.eat(",") {
                    break;
                }
            }
            self.need("}")?;
            self.need("from")?;
            let quote = self.take()?;
            if !matches!(quote, "'" | "\"") {
                return None;
            }
            let (path, _) = self.source.get(self.pos..)?.split_once(quote)?;
            let relative = path.starts_with("./") || path.starts_with("../");
            let js = path.ends_with(".js") || path.ends_with(".mjs");
            let valid = path
                .bytes()
                .all(|b| part(b) || matches!(b, b'.' | b'-' | b'/'));
            (relative && js && valid).then_some(())?;
            self.pos += path.len() + 1;
            self.need(";")?;
        }
        // Comment masking starts after imports in PackageEmitted.
        (!self.source.get(..self.pos)?.contains("//")).then_some(())
    }

    // Precedence does not change the extent of a binary chain. Only calls,
    // grouping and ternary operands introduce nested delimiters.
    fn value(&mut self, depth: u8) -> Option<()> {
        let next = depth.checked_sub(1)?;
        loop {
            while self.eat("-") {}
            match self.take()? {
                "(" => {
                    self.value(next)?;
                    self.need(")")?;
                }
                "true" | "false" => {}
                id if identifier(id) => {
                    if self.eat("(") && !self.eat(")") {
                        loop {
                            self.value(next)?;
                            if !self.eat(",") {
                                break;
                            }
                        }
                        self.need(")")?;
                    }
                }
                number => decimal(number.strip_suffix('n')?).then_some(())?,
            }
            let mut op = *self;
            if !matches!(op.take()?, "+" | "-" | "*" | "/" | "===" | "||" | "&&") {
                break;
            }
            *self = op;
        }
        if self.eat("?") {
            self.value(next)?;
            self.need(":")?;
            self.value(next)?;
        }
        Some(())
    }

    fn result(&mut self) -> Option<Range<usize>> {
        let start = self.start()?;
        self.value(128)?;
        Some(start..self.pos)
    }

    fn parameters(&mut self, arrow: bool) -> Option<BTreeSet<&'a str>> {
        let mut bindings = BTreeSet::new();
        if self.eat("(") {
            if !self.eat(")") {
                loop {
                    bindings.insert(self.name()?).then_some(())?;
                    if !self.eat(",") {
                        break;
                    }
                }
                self.need(")")?;
            }
        } else if arrow {
            bindings.insert(self.name()?);
        } else {
            return None;
        }
        if arrow {
            self.same_line()?;
            self.need("=>")?;
        }
        Some(bindings)
    }

    fn body(&mut self, arrow: bool, direct_only: bool) -> Option<Range<usize>> {
        let mut bindings = self.parameters(arrow)?;
        if !self.eat("{") {
            return if arrow { self.result() } else { None };
        }
        while self.eat("const") {
            // A throwing completion does not say whether this initializer
            // finished. Only a direct return has an unambiguous throw site.
            if direct_only {
                return None;
            }
            bindings.insert(self.name()?).then_some(())?;
            self.need("=")?;
            self.value(128)?;
            self.need(";")?;
        }
        self.need("return")?;
        self.same_line()?;
        let result = self.result()?;
        self.need(";")?;
        self.need("}")?;
        Some(result)
    }
}

/// The first binding starts at export or its declaration keyword. Each
/// subsequent binding of the same var/const starts at its local name.
fn package(source: &str, offset: usize, name: &str, threw: bool) -> Option<Range<usize>> {
    source.is_ascii().then_some(())?;
    let mut reader = Reader {
        source,
        comments: true,
        pos: 0,
    };
    let mut names = BTreeSet::new();
    reader.imports(&mut names)?;
    loop {
        let mut start = reader.start()?;
        if start > offset {
            return None;
        }
        reader.eat("export");
        let arrow = match reader.take()? {
            "function" => false,
            "var" | "const" => true,
            _ => return None,
        };
        loop {
            let id = reader.name()?;
            if !names.insert(id) || (start == offset && id != name) {
                return None;
            }
            if arrow {
                reader.need("=")?;
            }
            let span = reader.body(arrow, threw && start == offset)?;
            let more = arrow && reader.eat(",");
            if arrow && !more {
                reader.need(";")?;
            }
            if start == offset {
                if more {
                    // A comma must introduce another arrow declarator. Stop at
                    // the arrow without descending into that function body.
                    names.insert(reader.name()?).then_some(())?;
                    reader.need("=")?;
                    reader.parameters(true)?;
                }
                return Some(span);
            }
            if !more {
                break;
            }
            start = reader.start()?;
            if start > offset {
                return None;
            }
        }
    }
}

// Only these two operands can be extended by a comparison in ValueSource.
// Parentheses preserve the operand, unlike negation and logical chains.
#[derive(Clone, Copy)]
enum Operand {
    Input,
    Length,
    Other,
}

impl<'a> Reader<'a> {
    // Match Text.quoted without interpreting the string. Keep UTF-8 offsets
    // even for escaped line continuations and unpaired UTF-16 code units.
    fn quoted(&mut self, quote: char) -> Option<()> {
        let mut chars = self.source.get(self.pos..)?.chars();
        while let Some(c) = chars.next() {
            match c {
                q if q == quote => {
                    self.pos = self.source.len() - chars.as_str().len();
                    return Some(());
                }
                '\r' | '\n' => return None,
                '\\' => match chars.next()? {
                    '\r' if chars.as_str().starts_with('\n') => {
                        chars.next()?;
                    }
                    '0' if !chars
                        .as_str()
                        .as_bytes()
                        .first()
                        .is_some_and(u8::is_ascii_digit) => {}
                    '0'..='9' => return None,
                    'u' if chars.as_str().starts_with('{') => {
                        let (digits, tail) = chars.as_str()[1..].split_once('}')?;
                        if !digits.bytes().all(|b| b.is_ascii_hexdigit())
                            || u32::from_str_radix(digits, 16).ok()? > 0x10ffff
                        {
                            return None;
                        }
                        chars = tail.chars();
                    }
                    tag @ ('u' | 'x') => {
                        for _ in 0..if tag == 'x' { 2 } else { 4 } {
                            chars.next()?.is_ascii_hexdigit().then_some(())?;
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        None
    }

    fn binding(&mut self) -> Option<&'a str> {
        self.name()
            .filter(|&s| !matches!(s, "Object" | "Number" | "NaN" | "Infinity" | "undefined"))
    }

    fn zero(&mut self) -> Option<()> {
        if !self.eat("-") {
            self.eat("+");
        }
        self.need("0")
    }

    fn index(&mut self) -> Option<()> {
        matches!(self.take()?.as_bytes(), [b'0'..=b'7']).then_some(())
    }

    fn primary(&mut self, arg: &str, depth: u8) -> Option<Operand> {
        match self.take()? {
            "(" => {
                let inner = self.primitive(arg, depth)?;
                self.need(")")?;
                return Some(inner);
            }
            "'" => self.quoted('\'')?,
            "\"" => self.quoted('"')?,
            "Object" => {
                self.need(".")?;
                self.need("is")?;
                self.need("(")?;
                self.need(arg)?;
                self.need(",")?;
                self.zero()?;
                self.need(")")?;
            }
            "Number" => {
                self.need(".")?;
                matches!(self.take()?, "isFinite" | "isNaN").then_some(())?;
                self.need("(")?;
                self.need(arg)?;
                self.need(")")?;
            }
            "true" | "false" | "null" | "undefined" | "Infinity" | "NaN" => {}
            word if word == arg => {
                if self.eat(".") {
                    self.need("length")?;
                    return Some(Operand::Length);
                }
                let optional = self.eat("?.");
                if optional && self.eat("length") {
                    return Some(Operand::Other);
                }
                if self.eat("[") {
                    self.index()?;
                    self.need("]")?;
                } else if optional {
                    return None;
                } else {
                    return Some(Operand::Input);
                }
            }
            token => {
                let number = if matches!(token, "+" | "-") {
                    self.take()?
                } else {
                    token
                };
                let valid = decimal(number)
                    || number == "Infinity"
                    || (token != "+" && number.strip_suffix('n').is_some_and(decimal));
                valid.then_some(())?;
            }
        }
        Some(Operand::Other)
    }

    fn test(&mut self, arg: &str, depth: u8) -> Option<Operand> {
        if self.eat("!") {
            while self.eat("!") {}
            self.primary(arg, depth)?;
            return Some(Operand::Other);
        }
        match self.primary(arg, depth)? {
            Operand::Input if self.eat("===") || self.eat("!==") => {
                if !self.eat("null") && !self.eat("undefined") {
                    self.zero()?;
                }
            }
            Operand::Input if self.eat("==") || self.eat("!=") => self.need("null")?,
            Operand::Length if self.eat(">") => self.index()?,
            other => return Some(other),
        }
        Some(Operand::Other)
    }

    fn primitive(&mut self, arg: &str, depth: u8) -> Option<Operand> {
        let next = depth.checked_sub(1)?;
        let mut kind = self.test(arg, next)?;
        // Unparenthesized ?? cannot mix with && or ||.
        if self.eat("??") {
            loop {
                kind = Operand::Other;
                self.test(arg, next)?;
                if !self.eat("??") {
                    break;
                }
            }
        } else {
            while self.eat("&&") || self.eat("||") {
                kind = Operand::Other;
                self.test(arg, next)?;
            }
        }
        if self.eat("?") {
            self.primitive(arg, next)?;
            self.need(":")?;
            self.primitive(arg, next)?;
            kind = Operand::Other;
        }
        Some(kind)
    }
}

fn values(source: &str, offset: usize, name: &str) -> Option<Range<usize>> {
    let mut reader = Reader {
        source,
        comments: false,
        pos: 0,
    };
    let mut names = BTreeSet::new();
    loop {
        let start = reader.start()?;
        if start > offset {
            return None;
        }
        reader.eat("export");
        reader.need("function")?;
        let id = reader.binding()?;
        if !names.insert(id) || (start == offset && id != name) {
            return None;
        }
        reader.need("(")?;
        let arg = reader.binding()?;
        (arg != id).then_some(())?;
        reader.need(")")?;
        reader.need("{")?;
        reader.need("return")?;
        reader.same_line()?;
        let from = reader.start()?;
        reader.primitive(arg, 128)?;
        let span = from..reader.pos;
        reader.need(";")?;
        reader.need("}")?;
        if start == offset {
            return Some(span);
        }
    }
}

pub(super) fn expression(source: &str, offset: usize, name: &str) -> Option<Range<usize>> {
    completion(source, offset, name, false)
}

pub(super) fn completion(
    source: &str,
    offset: usize,
    name: &str,
    threw: bool,
) -> Option<Range<usize>> {
    if offset >= source.len() || !source.is_char_boundary(offset) {
        return None;
    }
    // The values grammar always requires a direct return.
    package(source, offset, name, threw).or_else(|| values(source, offset, name))
}

#[cfg(test)]
mod tests {
    use super::expression;

    #[test]
    fn package_values_return_offsets_match_the_original_module() {
        let src = include_str!("../examples/values.mjs");
        // Declaration byte offsets from examples/value-cases.json.
        for (at, name, text) in [
            (0, "fallback", r#"x ?? "missing""#),
            (51, "truthFallback", r#"x || "missing""#),
            (114, "firstUnit", "s.length > 0 ? s[0] : undefined"),
            (190, "signed", "x === 0 ? 0 : x"),
            (247, "keepZero", "Object.is(x, -0) ? -0 : x"),
            (316, "emoji", r"x ? '😀' : '\uD83D'"),
            (378, "rounded", "x ? 9007199254740993 : -0"),
        ] {
            let span = expression(src, at, name).unwrap();
            assert_eq!(src.get(span), Some(text), "{name}");
        }
        // A UTF-16 index, a scalar index and an interior UTF-8 byte are
        // all distinct from the correct byte offset after the emoji.
        assert_eq!(expression(src, 376, "rounded"), None);
        assert_eq!(expression(src, 375, "rounded"), None);
        assert_eq!(expression(src, src.find('😀').unwrap() + 1, "emoji"), None);
    }

    #[test]
    fn package_values_delimiters_and_line_continuations_stay_inside_strings() {
        let text = "x ? '漢\\'😀; } function hidden(v){return v;} // ' : \"\\\r\n\\u{1F600}\\x7d\"";
        let tail = "Number.isFinite(v) && !Object.is(v, +0) ? v?.[7] : (v ?? -Infinity)";
        let src =
            format!("function f(x){{return {text};}}\r\nexport function g(v){{return {tail};}}");
        let at = src.find("export function g").unwrap();
        assert_eq!(
            expression(&src, 0, "f").and_then(|r| src.get(r)),
            Some(text)
        );
        assert_eq!(
            expression(&src, at, "g").and_then(|r| src.get(r)),
            Some(tail)
        );
        assert_eq!(
            expression(&src, src.find("function hidden").unwrap(), "hidden"),
            None
        );
    }

    #[test]
    fn package_values_refuse_ambiguous_or_unsupported_return_boundaries() {
        for body in [
            r"'\u{110000}'",
            r"'\u{}'",
            r"'\uD83'",
            r"'\x4g'",
            r"'\01'",
            "'open",
            "'raw\nbreak'",
            "\r\n'x'",
            "x?.[8]",
            "x.length > 8",
            "x?.other",
            "x ?? 0 || 1",
            "x || 0 ?? 1",
            "x === 0 ? 'a'",
            "x == 0",
            "Object.is(x, 1)",
            "Number.isNaN(y)",
            "+1n",
            "0; return x",
        ] {
            let src = format!("function f(x){{return {body};}}\nfunction g(x){{return x;}}");
            assert_eq!(expression(&src, 0, "f"), None, "{body:?}");
        }
    }

    #[test]
    fn package_return_offsets_are_original_bytes() {
        let src = "import { f as get, g } from '../ops.mjs';\r\n\
            // function pick(x) { return false; }\r\n\
            export function pick(x) {\r\n\
            const returnValue = get(x); // return fake; }\r\n\
            const y = g(returnValue, x);\r\n\
            return\t (returnValue + // ; ) }\r\n y) // end\r\n; }";
        let at = src.find("export").unwrap();
        let start = src.find("(returnValue +").unwrap();
        let end = src.find(" // end").unwrap();
        assert_eq!(expression(src, at, "pick"), Some(start..end));
        assert_eq!(expression(src, src.find("function").unwrap(), "pick"), None);
        assert_eq!(expression(src, src.find("const y").unwrap(), "y"), None);
    }

    #[test]
    fn package_concise_and_block_arrows() {
        let src = "function h(a,b){return a+b;} export var first=(x,y)=>\r\n\
            h(x, h(y, 0n)) // , bogus = () => 4n;\r\n , second=x=>{const a=first(x,x);return a;},\
            third=()=>true;const last = () => second(1n);export {last as run};";
        for (anchor, name, expected) in [
            ("function", "h", "a+b"),
            ("export var", "first", "h(x, h(y, 0n))"),
            ("second=x", "second", "a"),
            ("third=", "third", "true"),
            ("const last", "last", "second(1n)"),
        ] {
            let at = src.find(anchor).unwrap();
            assert_eq!(
                expression(src, at, name).and_then(|r| src.get(r)),
                Some(expected)
            );
        }
        assert_eq!(expression(src, src.find("first=").unwrap(), "first"), None);
        assert_eq!(
            expression(src, src.find("second(1n)").unwrap(), "second"),
            None
        );
        assert_eq!(
            expression(src, src.find("const last").unwrap(), "run"),
            None
        );
    }

    #[test]
    fn package_return_identical_text_is_not_searched() {
        let src = "const a=x=>x,b=x=>x;function f(x){const y=x;return x;}";
        for (anchor, name, tail) in [("b=x", "b", "x;function"), ("function", "f", "x;}")] {
            let start = src.find(tail).unwrap();
            assert_eq!(
                expression(src, src.find(anchor).unwrap(), name),
                Some(start..start + 1)
            );
        }
    }

    #[test]
    fn package_conditional_return_with_nested_calls() {
        let expected = "x === 0n || b && c ? (b ? x : -x) : g(-1n, h()) / 2n";
        let src = format!("const f=(x,b,c)=>{expected};");
        assert_eq!(
            expression(&src, 0, "f").and_then(|r| src.get(r)),
            Some(expected)
        );
    }

    #[test]
    fn package_uncertain_return_has_no_range() {
        for prefix in [
            "function f(){const x=1n;}",
            "function f(){return // no value\r\n1n;}",
            "function f(){return 1n}",
            "function f(){return h((1n);}",
            "function f(){return 1n;return 2n;}",
            "function f(){return 1n,2n;}",
            "function f(){return 'return';}",
            "function f(){return /* x */true;}",
            "function f(){return 01n;}",
            "function f(){return --1n;}",
            "var f=x\r=>x;",
            "const f=x=>x",
            "const f=x=>x, y;",
            "const f=x=>x, y=1n;",
            "const f=x=>h(x,);",
            "const f=x=>x?1n;",
            "const f=x=>x);",
            "const f=x=>x=>x;",
            "var f=x=>{const x=1n;return x;};",
            "const f=()=>{return 0n;}",
        ] {
            let src = format!("{prefix}\nfunction g(){{return true;}}");
            assert_eq!(expression(&src, 0, "f"), None, "{prefix}");
        }
        assert_eq!(expression("const f=x=>x;", usize::MAX, "f"), None);
        assert_eq!(expression("πconst f=x=>x;", 1, "f"), None);
    }
}
