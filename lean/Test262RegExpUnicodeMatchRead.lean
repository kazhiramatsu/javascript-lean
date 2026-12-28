import Test262RegExpUnicodeMatchRun

/-! Read the entire script. An array observation may follow a
lastIndex assignment, while a scalar is compared directly or through
the result binding. The method is resolved from the computed symbol. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpUnicodeMatch
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)
open RegExpProtocol.Parser (computed assertion)
open RegExpParts.Parser (fixed)

def literal (word : String) := (RegExpUnicodeLiteral.read true word).map RegExpParts.Literal.parsed

def query : Tokens → Option Program
  | .word "assert" :: .dot :: .word name :: .lp :: .word pat :: xs => do
    let p ← literal pat
    let .lp :: .text s :: .rp :: .comma :: ts ← computed .search xs | none
    let (expected,[]) ← assertion name ts | none
    return .query (scalar p s expected)
  | _ => none

def replace : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word pat :: xs => do
    guard (fresh fixed name)
    let p ← literal pat
    let .lp :: .text s :: .comma :: .text r :: .rp :: .semi ::
      .word "assert" :: .dot :: .word method :: .lp :: .word varName :: .comma :: tail ←
        computed .replace xs | none
    guard (name = varName)
    let (expected,[]) ← assertion method tail | none
    return .replace r (scalar p s expected)
  | _ => none

def read (ts : Tokens) :=
  query ts <|> replace ts <|>
    (RegExpItems.Parser.read literal RegExpItems.Program.mk ts).map Program.array

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpUnicodeMatch
