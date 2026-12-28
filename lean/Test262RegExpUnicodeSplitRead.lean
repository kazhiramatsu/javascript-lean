import Test262RegExpUnicodeSplitRun

/-! Accept only a Unicode literal, one string subject and a nonempty
sequence of observations on the fresh result variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpUnicodeSplit
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)
open RegExpProtocol.Parser (computed)
open RegExpParts.Parser (fixed goals)

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word pattern :: xs => do
    guard (fresh fixed name)
    let p ← RegExpUnicodeLiteral.read true pattern
    let .lp :: .text subject :: .rp :: .semi :: tail ← computed .split xs | none
    let (first,rest) ← RegExpItems.Parser.goal name tail
    let (gs,[]) ← goals name rest.length rest | none
    return ⟨p,subject,first :: gs⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpUnicodeSplit
