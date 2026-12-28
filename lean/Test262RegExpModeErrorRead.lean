import Test262RegExpModeErrorRun
import Test262RegExpUnicodeScan
import Test262BigIntMethodRead

/-! Calling the intrinsic as a function is deliberate. The two
arguments originate in decoded String literals, and an optional
trailing diagnostic string cannot affect syntax validation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModeError
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (close blockEnd)

def read : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "RegExp" :: .lp ::
      .text s :: .comma :: .text f :: .rp :: tail => do
    let [] ← close none (← blockEnd tail) | none
    return ⟨s,some f⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpModeError
