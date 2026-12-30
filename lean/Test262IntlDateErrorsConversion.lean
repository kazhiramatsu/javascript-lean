import Test262IntlRangeErrorsRun
import ObjectIntlDateInput

/-!
Every predicted failure occurs before reaching any localized
formatting or part allocation. The exception preserves the conversion
state. Distinct prototypes separate range and user-thrown errors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateErrors
open Values Objects


open Intl.DateInput (Next)
open IntlRangeErrors (Term Failure Action accurate)
open IntlRangeErrors.Scene (V Store Clock Stable rangeId)

def output (h : Store) (A : Type) : Failure → Outcome Unit A
  | .typeError => (.typeError,h)
  | .rangeError => Intl.DateInput.exception rangeId h
  | .marker => IntlRangeErrors.Scene.thrown h

theorem output_heap (e : Failure) (h : Store) (A : Type) : (output h A e).2 = e.after h := by
  cases e <;> rfl

def expect (arg : Term) : Option Failure :=
  if arg = IntlRangeErrors.undef then none else
  match arg.plan .date with
  | some (.success true) => some .rangeError
  | some .typeError => some .typeError
  | some .marker => some .marker
  | _ => none

def outcome (clock : Clock) (h : Store) (arg : Term) {A : Type} (k : Next Unit A) :=
  Intl.DateInput.argument (IntlRangeErrors.Scene.ops clock) rangeId
    (.ofInt clock.milliseconds) (arg.value clock 0) h k

variable {h : Store} {arg : Term} {e : Failure}

theorem before (clock : Clock) (stable : Stable h)
    (ok : expect arg = some e) {A : Type} (k : Next Unit A) :
    outcome clock h arg k = some (output h A e) := by
  unfold outcome
  rw [expect] at ok
  split at ok
  · contradiction
  next supplied =>
    have present : arg.value clock 0 ≠ Objects.Value.undef :=
      fun eq => supplied ((IntlRangeErrors.absent_iff clock 0 arg).mp eq)
    cases plan : arg.plan .date with
    | none => rw [plan] at ok; cases ok
    | some action =>
      rw [plan] at ok
      have ran := accurate clock 0 stable plan
      cases action with
      | typeError =>
        cases ok
        exact Intl.DateInput.conversion present ran ..
      | marker =>
        cases ok
        exact Intl.DateInput.conversion present ran ..
      | success b =>
        cases b with
        | false => cases ok
        | true =>
          cases ok
          obtain ⟨v,read,bad⟩ := ran
          exact Intl.DateInput.invalid present read bad ..

theorem output_pair (e : Failure) (h : Store) : output h Intl.Endpoints.Pair e = e.out h := by
  cases e <;> rfl

def Caught (clock : Clock) (h : Store) (arg : Term) (e : Failure) : Prop :=
  ∀ (A : Type) (k : Next Unit A), outcome clock h arg k = some (output h A e)

theorem distinct {clock : Clock} {other : Failure}
    (hit : Caught clock h arg e) (also : Caught clock h arg other) : e = other := by
  let stop : Next Unit Intl.Endpoints.Pair := fun _ _ => none
  have eq := Option.some.inj ((hit _ stop).symm.trans (also _ stop))
  rw [output_pair,output_pair] at eq
  exact Failure.distinct eq

end JsProof.Test262.IntlDateErrors
