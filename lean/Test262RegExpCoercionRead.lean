import Test262RegExpCoercionRun

/-! A lexical catch parameter is distinct from every global.
The diagnostic prefix is an inert string. Every accepted body
contains a single assertion and consumes the whole script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCoercion
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open RegExpIdentity.Parser (localName endOf)

def test : Reader Expected
  | .word "instanceof" :: .word "SyntaxError" :: .comma :: .word "true" :: xs =>
    some (.syntaxError,xs)
  | .comma :: .text s :: xs => some (.string s,xs)
  | _ => none

def handler (x : Invocation) : Tokens → Option Program
  | .rp :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word name :: .rp :: .lc ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word ref :: xs => do
    guard (localName [] name ∧ name = ref)
    let (expected,tail) ← test xs
    let .rc :: rest ← close none tail | none
    guard (endOf x.declaration rest)
    return ⟨x,expected⟩
  | _ => none

def read : Tokens → Option Program
  | .word "try" :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: .lp :: ts => do
    let (x,tail) ← invocation [] ts
    handler x tail
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpCoercion
