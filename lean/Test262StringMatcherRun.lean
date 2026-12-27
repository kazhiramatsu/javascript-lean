import Test262StringMatcherDispatch

/-! Prototype assignments and throwing accessors share the same
protocol execution. On abrupt completion the existing StringFlags
error projection reads the actual error's constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatcher

inductive Program where
  | abrupt (b : StringFlags.Block)
  | recording (p : Script)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .abrupt b => StringFlags.check [b]
  | .recording p => run p

def Verified : Program → Prop
  | .abrupt b => StringFlags.Verified [b]
  | .recording p => Captured p

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | abrupt _ => exact StringFlags.verified ok
  | recording _ => exact captured ok

end JsProof.Test262.StringMatcher
