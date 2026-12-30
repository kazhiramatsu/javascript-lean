import Test262ShadowCall

/-!
Every accepted addition or multiplication has an exact integer result
with a checked dyadic image. Negative zero is not admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

inductive Op where
  | plus | times
  deriving Repr, Lean.ToExpr

def Op.eval (op : Op) (x y : Nat) :=
  match op with
  | .plus => x+y
  | .times => x*y

def asNum (x : Nat) := Datum.number (.ofNat x)

/-- The candidate quotient is untrusted. Recheck the binary64 input,
including its sign at zero, and the exact numerator. -/
def recover (d : Datum) : Option Nat := do
  let z ← NumberOps.numerator d
  let n := z.natAbs / NumberOps.scale
  if n ≤ 1000000 ∧ d = asNum n ∧ z = (n : Int) * (NumberOps.scale : Int) then some n else none

theorem recovered (ok : recover d = some n) :
    d = asNum n ∧ NumberOps.Exact d n := by
  rw [recover] at ok
  cases e : NumberOps.numerator d with
  | none => rw [e] at ok;cases ok
  | some z =>
    rw [e] at ok
    dsimp only [Option.bind_eq_bind,Option.bind] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨h.2.1,e.trans (congrArg some h.2.2)⟩
    · cases ok

def compute (op : Op) (a b : Datum) : Option Datum := do
  let n ← recover a
  let m ← recover b
  let k := op.eval n m
  let out := asNum k
  if recover out = some k then some out else none

def Correct (op : Op) (a b out : Datum) :=
  ∃ n m : Nat, NumberOps.Exact a n ∧ NumberOps.Exact b m ∧
    out = asNum (op.eval n m) ∧ NumberOps.Exact out (op.eval n m)

theorem exact_result (ok : compute op a b = some out) : Correct op a b out := by
  rw [compute] at ok
  obtain ⟨n,an,h⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨m,bm,z⟩ := Objects.Assign.bind_some_iff.mp h
  dsimp only at z
  split at z
  · rename_i checked
    cases z
    exact ⟨n,m,(recovered an).2,(recovered bm).2,rfl,(recovered checked).2⟩
  · cases z

end JsProof.Test262.ShadowEffects
