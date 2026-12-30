import Test262RegExpEvalInvalidRun
import Test262RegExpInvalidRead

/-! The outer Script permits one new expression with eval on the flags
argument. RegExpScan enforces the restricted line following throw.
The existing handler grammar requires a consistent local catch name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalInvalid
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens)

abbrev lexAll := RegExpScan.lexAll

def read : Tokens → Option Program
  | .word "try" :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
    .lp :: .text _ :: .sign false :: .lp :: .word "new" :: .word "RegExp" :: .lp ::
    .text p :: .comma :: .word "eval" :: .lp :: .text src :: .rp :: .rp :: tail => do
    RegExpInvalid.Parser.handler tail
    return ⟨p,← argument src⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpEvalInvalid
