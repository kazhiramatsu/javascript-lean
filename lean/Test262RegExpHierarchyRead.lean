import Test262RegExpHierarchyPath

/-! Script entry points for constructor aliases, prototype writes,
receiver tags and missing internal slots. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHierarchy
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpKind.Parser (queries family expected)
open BigIntMethod.Parser (blockEnd)

def rows : Tokens → Option Program
  | .word "var" :: .word x :: .gt :: .word "RegExp" :: .dot :: .word "prototype" ::
      .dot :: .word "constructor" :: .semi :: ts => do
    guard (name [] x)
    let (ref,tail) ← constructed x ts
    guard (!tail.isEmpty)
    return .viaConstructor (← queries ref false tail.length tail)
  | .word "var" :: .word x :: .gt :: .word "Object" :: .dot :: .word "prototype" ::
      .dot :: .word "toString" :: .dot :: .word "call" :: .lp :: .word "RegExp" ::
      .dot :: .word "prototype" :: .rp :: .semi :: .word "assert" :: .dot ::
      .word "sameValue" :: .lp :: .word ref :: ts => do
    guard (name [] x && x == ref)
    tag false ts
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word f :: .dot ::
      .word "prototype" :: .dot :: .word "isPrototypeOf" :: .lp :: .word "RegExp" ::
      .dot :: .word "prototype" :: .rp :: .comma :: ts => do
    let (b,tail) ← expected ts
    guard (done tail)
    return .isPrototype (← family f) b
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "RegExp" :: .dot :: .word "prototype" ::
      .dot :: .word "exec" :: .lp :: .text s :: .rp :: ts => do
    let tail ← blockEnd ts
    guard (done tail)
    return .exec s
  | ts => do
    if let some (x,tail) := constructed "RegExp" ts then
      assigned x tail <|> probe (some x) tail
    else probe none ts

end Parser

def parse (ts : Lex.Tokens) := Parser.rows (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpHierarchy
