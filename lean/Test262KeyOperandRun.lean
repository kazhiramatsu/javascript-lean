import Test262KeyOperandObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyOperand
open Objects

structure Program where
  setup : List Setup
  request : Request
  typeError : Bool
  assertions : List Test
  deriving Repr, Lean.ToExpr

def OutcomeOK (expected : Bool) : Answer → Prop
  | .normal _ => expected = false
  | .typeError => expected = true
  | .throwValue _ => False

def agrees (expected : Bool) : Answer → Bool
  | .normal _ => !expected
  | .typeError => expected
  | .throwValue _ => false

def check (p : Program) : Bool := Id.run do
  let some h := build initial p.setup | return false
  let some c := prepare h p.request | return false
  let some (r,t) := execute c | return false
  return agrees p.typeError r && answers t r p.assertions

def Verified (p : Program) : Prop :=
  ∃ h c r t, build initial p.setup = some h ∧ prepare h p.request = some c ∧
    Executes c (r,t) ∧ OutcomeOK p.typeError r ∧
    ∀ a ∈ p.assertions, Holds t r a

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases init : build initial p.setup with
  | none => rw [init] at ok;cases ok
  | some h =>
    rw [init] at ok
    dsimp only at ok
    cases ready : prepare h p.request with
    | none => rw [ready] at ok;cases ok
    | some c =>
      rw [ready] at ok
      dsimp only at ok
      cases ran : execute c with
      | none => rw [ran] at ok;cases ok
      | some out =>
        obtain ⟨r,t⟩ := out
        rw [ran] at ok
        obtain ⟨ag,tests⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨h,c,r,t,init,ready,execute_iff.mp ran,?_,observed tests⟩
        cases r with
        | normal => cases err : p.typeError <;> rw [err] at ag <;> cases ag <;> rfl
        | typeError => exact ag
        | throwValue => cases ag

theorem deterministic {p : Program} {h c a t h' c' a' t'}
    (left : build initial p.setup = some h) (right : build initial p.setup = some h')
    (l : prepare h p.request = some c) (r : prepare h' p.request = some c')
    (one : Executes c (a,t)) (two : Executes c' (a',t')) : a = a' ∧ t = t' := by
  cases Option.some.inj (left.symm.trans right)
  cases Option.some.inj (l.symm.trans r)
  cases Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two))
  exact ⟨rfl,rfl⟩

end JsProof.Test262.KeyOperand
