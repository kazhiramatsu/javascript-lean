import Test262RegExpBuiltField

/-! Run one construction to completion, then perform each of the
ordered reads on the returned identity in the resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBuilt

structure Program where
  input : RegExpCoercion.Invocation
  probes : List Probe
  deriving Lean.ToExpr, Repr

def check (p : Program) :=
  match create p.input with
  | some b => p.probes.all (probe b)
  | none => false

def Verified (p : Program) := ∃ b, Created p.input b ∧ Checked b p.probes

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next b hit => exact ⟨b,created hit,checked ok⟩
  next => cases ok

end JsProof.Test262.RegExpBuilt
