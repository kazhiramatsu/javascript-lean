import ObjectArraySort
import ObjectArraySpeciesTrace
import ObjectArrayCreate

/-!
Failure before the first element operation in ECMA-262 (2025) §§23.1.3.21,
28, 31, 33–35 and 39. No suffix is simulated. A successful setup, an
unsupported action and an abrupt completion remain distinguishable. A
failure has the same result and heap at every work budget, including zero.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Reservation
open Values

inductive Request where
  | callback (r : ArrayCallback.Request)
  | edit (r : ArrayUpdate.Request)
  | copy (r : ArrayRange.Request)
  | sort (r : ArraySort.Request)

structure Hooks (S : Type) where
  callback : ArrayCallback.Ops S
  edit : ArrayEdit.Ops S
  copy : ArrayRange.Ops S
  sort : ArraySort.Ops S

inductive Fault where
  | type
  | thrown (value : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

def Fault.as {α : Type} : Fault → Completion α
  | .type => .typeError
  | .thrown v => .throwValue v

variable {S : Type}

def failure {α : Type} : Outcome S α → Option (Fault × Heap S)
  | (.typeError,t) => some (.type,t)
  | (.throwValue e,t) => some (.thrown e,t)
  | (.normal _,_) => none

def early (ops : Hooks S) (h : Heap S) : Request → Option (Fault × Heap S)
  | .callback r => (ArrayCallback.prepare ops.callback h r).bind failure
  | .edit r => (ArrayUpdate.prepare ops.edit h r).bind failure
  | .copy r => (ArrayRange.prepare ops.copy h r).bind failure
  | .sort r => (ArraySort.prepare ops.sort h r).bind failure

def Runs (ops : Hooks S) (h : Heap S) (out : Outcome S Value) : Request → Prop
  | .callback r => ArrayCallback.Executes ops.callback h r ⟨out.1,out.2,[]⟩
  | .edit r => ArrayUpdate.Executes ops.edit h r out 0
  | .copy r => ArrayRange.Executes ops.copy h r out 0
  | .sort r => ArraySort.Executes ops.sort h r out 0

def invoke (ops : Hooks S) (h : Heap S) (fuel : Nat) : Request → Option (Outcome S Value)
  | .callback r => ArrayCallback.invoke ops.callback h r fuel
  | .edit r => ArrayUpdate.invoke ops.edit h r fuel
  | .copy r => ArrayRange.invoke ops.copy h r fuel
  | .sort r => ArraySort.invoke ops.sort h r fuel

variable {ops : Hooks S} {h t : Heap S} {r : Request} {f : Fault}

theorem failure_iff {α : Type} {a : Option (Outcome S α)} :
    a.bind failure = some (f,t) ↔ a = some (f.as,t) := by
  cases a with
  | none => constructor <;> intro e <;> cases e
  | some y =>
    obtain ⟨x,u⟩ := y
    cases x <;> cases f <;> constructor <;> intro e <;> cases e <;> rfl

theorem runs (bad : early ops h r = some (f,t)) : Runs ops h (f.as,t) r := by
  cases r <;> rw [early,failure_iff] at bad <;> unfold Runs <;>
    cases f <;> first | exact .typeError bad | exact .thrown bad

theorem every_budget (bad : early ops h r = some (f,t)) (fuel : Nat) :
    invoke ops h fuel r = some (f.as,t) := by
  cases r <;> rw [early,failure_iff] at bad <;> rw [invoke]
  · rw [ArrayCallback.invoke,ArrayCallback.run,bad];cases f <;> rfl
  · rw [ArrayUpdate.invoke,bad];cases f <;> rfl
  · rw [ArrayRange.invoke,bad];cases f <;> rfl
  · rw [ArraySort.invoke,bad];cases f <;> rfl

theorem unique (a : early ops h r = some (f,t)) {g : Fault} {u : Heap S}
    (b : early ops h r = some (g,u)) : f = g ∧ t = u :=
  Prod.mk.inj (Option.some.inj (a.symm.trans b))

-- Construct(%Array%, [𝔽(n)]) follows the numeric length path. The
-- integer bound below guarantees the exact conversion of n to Number.
theorem invalid_length {n : Nat} (large : Arrays.maxLength < n)
    (safe : n ≤ 2^53) (proto : Option ObjectId) :
    Arrays.Constructs proto [.primitive (.number (.ofNat n))] none := by
  apply Arrays.Constructs.invalid
  cases bounded : Arrays.asLength (.ofNat n) with
  | none => rfl
  | some j =>
    obtain ⟨fits,_,units,_⟩ := (Arrays.asLength_iff _ _).mp bounded
    rw [Number.natural_exact safe] at units
    have same : n = j :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
        (Prod.mk.inj (Option.some.inj units)).2
    subst j
    exact False.elim ((Nat.not_le_of_lt large) fits)

end JsProof.Objects.Reservation
