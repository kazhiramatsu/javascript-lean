import Test262DateWrappedTextSteps
import Test262StringLiteralScan

/-! Single assertion, boxed String input and integer or NaN result.
Negative zero is not silently mapped to positive zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateWrappedText
open Objects Dates
open Values (Text)
open BoxedBrand (State Receiver freshId)
open GeneratorMeta (key V)

abbrev lexAll := StringLiteralScan.lexAll

structure Program where
  units : Text
  expected : Epoch
  deriving Lean.ToExpr

def expected : List Lex.Kind → Option (Epoch × List Lex.Kind)
  | .decimal n :: tail => some (.finite n,tail)
  | .sign true :: .decimal (n+1) :: tail => some (.finite (.negSucc n),tail)
  | .word "NaN" :: tail => some (.invalid,tail)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "new" :: .word "Date" :: .lp :: .word "new" :: .word "String" ::
      .lp :: .text s :: .rp :: .rp :: .dot :: .word "valueOf" :: .lp :: .rp ::
      .comma :: xs := ts.map Lex.Token.kind | none
  let (e,ys) ← expected xs
  guard e.safe
  match ys with
  | [.comma,.text _,.rp,.semi] | [.rp,.semi] => return ⟨s,e⟩
  | _ => none

end JsProof.Test262.DateWrappedText
