//! Display ranges for the first-order ESM fragment in PackageArrow.
//! Only walk the prefix up to the given declaration. Never search for a
//! name or a return statement in the remainder of the module.
use std::collections::BTreeSet;
use std::ops::Range;

fn part(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'_' | b'$')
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
    // Always the end of the last consumed token, before any trailing trivia.
    pos: usize,
}

impl<'a> Reader<'a> {
    fn start(&self) -> Option<usize> {
        let mut rest = self.source.get(self.pos..)?;
        loop {
            rest = rest.trim_start_matches([' ', '\t', '\r', '\n']);
            if !rest.starts_with("//") {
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
            [b'=', b'=', b'=', ..] => 3,
            [b'=', b'>', ..] | [b'&', b'&', ..] | [b'|', b'|', ..] => 2,
            [b'-', b'-', ..] | [b'+', b'+', ..] | [b'*', b'*', ..] | [b'/', b'*', ..] => {
                return None;
            }
            [c, ..] if b"(){};,?:=+-*/'\"".contains(c) => 1,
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
                number => {
                    let ds = number.strip_suffix('n')?;
                    if ds.is_empty()
                        || (ds.starts_with('0') && ds != "0")
                        || !ds.bytes().all(|b| b.is_ascii_digit())
                    {
                        return None;
                    }
                }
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

    fn body(&mut self, arrow: bool) -> Option<Range<usize>> {
        let mut bindings = self.parameters(arrow)?;
        if !self.eat("{") {
            return if arrow { self.result() } else { None };
        }
        while self.eat("const") {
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
pub(super) fn expression(source: &str, offset: usize, name: &str) -> Option<Range<usize>> {
    if offset >= source.len() || !source.is_ascii() {
        return None;
    }
    let mut reader = Reader { source, pos: 0 };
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
            let span = reader.body(arrow)?;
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

#[cfg(test)]
mod tests {
    use super::expression;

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
