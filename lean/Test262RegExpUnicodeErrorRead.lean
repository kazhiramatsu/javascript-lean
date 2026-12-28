import Test262RegExpUnicodeErrorRun
import Test262RegExpUnicodeScan
import Test262BigIntMethodRead

/-! Each assert.throws invokes the same global constructor as a
function with exactly two string arguments in a fresh empty closure.
The callback cannot mutate the realm or catch the syntax error. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeError
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close blockEnd)
open Objects.RegExpFault (Input)

def row : Reader Input
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "RegExp" :: .lp ::
      .text s :: .comma :: .text f :: .rp :: tail => do
    guard (f = [117])
    return (⟨s,some f⟩,← close none (← blockEnd tail))
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | k+1,ts => do
    let (x,tail) ← row ts
    return x :: (← rows k tail)
  | _,_ => none

end Parser
def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpUnicodeError
