import Test262ObjectPrototypeCallRealm

/-! The same heaps and observed values justify the complete source
assertions. The subtype branch can only catch the same-realm TypeError.
The explicit Test262Error following the bad call is unreachable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ObjectPrototypeCall
open Values

inductive Program where
  | deleted (other : Datum) (expected : Bool)
  | construct (other : Datum) (positive : Bool) (a b c : Text)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .deleted other expected => decide (tag ≠ .primitive other) && expected
  | .construct other positive a b c =>
    decide ((.object 7 : V) ≠ .primitive other) && positive &&
      decide (tag = .primitive (.text ((a ++ b) ++ c)))

def Verified : Program → Prop
  | .deleted other expected => Deleted ∧ tag ≠ .primitive other ∧ expected = true
  | .construct other positive a b c => Constructed ∧ (.object 7 : V) ≠ .primitive other ∧
      positive = true ∧ tag = .primitive (.text ((a ++ b) ++ c))

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | deleted =>
    obtain ⟨notSame,yes⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨deleted,of_decide_eq_true notSame,yes⟩
  | construct =>
    obtain ⟨both,same⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨notSame,yes⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨constructed,of_decide_eq_true notSame,yes,of_decide_eq_true same⟩

end JsProof.Test262.ObjectPrototypeCall
