import Test262TypedArrayConstructorRead

/-! Preserve left-to-right argument preparation, including singleton
arrays such as [0]. The cursor counts fresh visible identities. No
closure in the argument list is invoked by EvaluateNew. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConstructors
abbrev Actual := Constructors.Actual

def Argument.run (start : Nat) : TypedArrayConstructors.Argument → Actual × Nat
  | .actual a => a.run start
  | .single literal => (.array start [literal.value],start+1)

inductive Prepared : Nat → TypedArrayConstructors.Argument → Actual → Nat → Prop where
  | common : Constructors.ArgumentStep start a value stop → Prepared start (.actual a) value stop
  | single : Prepared start (.single x) (.array start [x.value]) (start+1)

inductive Evaluated : Nat → List TypedArrayConstructors.Argument → List Actual → Nat → Prop where
  | nil : Evaluated n [] [] n
  | cons : Prepared i x v j → Evaluated j xs vs k →
      Evaluated i (x :: xs) (v :: vs) k

def evaluate (start : Nat) : List TypedArrayConstructors.Argument → List Actual × Nat
  | [] => ([],start)
  | x :: xs =>
    let (v,mid) := x.run start
    let (vs,last) := evaluate mid xs
    (v :: vs,last)

variable {start stop : Nat} {arg : TypedArrayConstructors.Argument} {val : Actual}
  {args : List TypedArrayConstructors.Argument} {actual : List Actual}

theorem prepared_iff : Prepared start arg val stop ↔ arg.run start = (val,stop) := by
  constructor
  · intro prepared
    cases prepared with
    | common step => cases step <;> rfl
    | single => rfl
  · intro eq
    have ok : Prepared start arg (arg.run start).1 (arg.run start).2 := by
      cases arg with
      | actual a => exact .common (a.step _)
      | single => exact .single
    rw [eq] at ok
    exact ok

theorem eval_steps (start : Nat) (args : List TypedArrayConstructors.Argument) :
    Evaluated start args (evaluate start args).1 (evaluate start args).2 := by
  induction args generalizing start with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (prepared_iff.mpr rfl) (ih _)

theorem evaluated_iff : Evaluated start args actual stop ↔ evaluate start args = (actual,stop) := by
  constructor
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih =>
      rw [evaluate,prepared_iff.mp first]
      dsimp only
      rw [ih]
  · intro eq
    have ok := eval_steps start args
    rw [eq] at ok
    exact ok

theorem Evaluated.unique {values : List Actual} {last : Nat}
    (left : Evaluated start args actual stop) (right : Evaluated start args values last) :
    values = actual ∧ last = stop := by
  cases (evaluated_iff.mp left).symm.trans (evaluated_iff.mp right)
  exact ⟨rfl,rfl⟩

theorem Evaluated.arity (steps : Evaluated start args actual stop) :
    actual.length = args.length := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Evaluated.monotone (steps : Evaluated start args actual stop) : start ≤ stop := by
  induction steps with
  | nil => exact Nat.le_refl _
  | cons first _ ih =>
    apply Nat.le_trans _ ih
    cases first with
    | single => exact Nat.le_succ _
    | common step =>
      cases step <;> first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_add_right _ _

end JsProof.Test262.TypedArrayConstructors
