import Test262RegExpNameEvalRun
import Test262RegExpArrowScan

/-! A complete sequence of assert.throws calls with primitive
messages. Retain the restricted line check on the joined token
stream even when a replay cut falls inside the arrow header. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNameEval
open TypedArrayBrands (Tokens Reader)
abbrev lexAll := RegExpArrowScan.lexAll

def row : Reader Values.Text
  | .word "assert" :: .dot :: .word "throws" :: .lp ::
      .word "SyntaxError" :: .comma :: .lp :: .rp :: .word "=>" ::
      .word "eval" :: .lp :: .text s :: .rp :: xs => do
    guard (Objects.RegExpLiteralName.token s).isSome
    return (s,← BigIntMethod.Parser.close none xs)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (s,rest) ← row ts
    return s :: (← rows n rest)
  | 0,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && RegExpArrowScan.permitted ts)
  rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpNameEval
