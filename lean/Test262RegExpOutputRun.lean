import Test262RegExpOutputElement

/-! Only a complete successful execution proves the Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput

inductive Program where
  | conversion (c : Conversion)
  | projection (q : Projection)
  deriving Lean.ToExpr

def check : Program → Bool
  | .conversion c => decide (c.run = some true)
  | .projection q => decide (q.run = some true)

def Verified : Program → Prop
  | .conversion c => c.Correct
  | .projection q => q.Correct

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | conversion => exact conversion (of_decide_eq_true ok)
  | projection => exact projection (of_decide_eq_true ok)

end JsProof.Test262.RegExpOutput
