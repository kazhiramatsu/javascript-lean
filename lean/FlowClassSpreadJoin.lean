import FlowClassSpreadSlots

/-! Adjacent argument lists compose even when the left side has
    already stopped. No operation in the remaining suffix is started. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SpreadScripts.SpreadFlow
open Flow (Runs)
open Flow.Linear (Cell machine expansion effect runs_iff sequence)
open JsProof.Spread (End Access)

variable {s t : State} {c : Cursor} {env : Setup}

def Trace (env : Setup) (s : State) (xs : List Slot) (t : State) (c : Cursor) :=
  Flow.VM.Trace expansion (Flow.VM.start (slots env xs) (s,c))
    (Flow.VM.start (.done ()) (t,c))

theorem trace_iff {xs} : Trace env s xs t c ↔ Evaluates env s xs t :=
  Flow.VM.execution_iff.trans slots_iff

theorem executed {xs} : Trace env s xs t c ↔ execute env s xs = some t :=
  trace_iff.trans (execute_iff ..).symm

theorem stopped {e} (bad : s.failure = some e) (env : Setup) (suffix : List Slot) (c : Cursor) :
    Trace env s suffix s c :=
  executed.mpr (abort_preserves bad env suffix)

theorem joined (env : Setup) (s : State) (xs ys : List Slot) :
    execute env s (xs ++ ys) = (execute env s xs >>= fun mid => execute env mid ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,execute,execute]
    cases bad : s.failure with
    | some err => exact (abort_preserves bad env ys).symm
    | none =>
      cases classify env x with
      | none => rfl
      | some a =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases a.eval s with
        | none => rfl
        | some u => exact ih u

theorem append {xs ys} : Trace env s (xs ++ ys) t c ↔
    ∃ mid, Trace env s xs mid c ∧ Trace env mid ys t c := by
  rw [executed,joined]
  constructor
  · intro eq
    cases found : execute env s xs with
    | none => rw [found] at eq; cases eq
    | some u =>
      rw [found] at eq
      exact ⟨_,executed.mpr found,executed.mpr eq⟩
  · rintro ⟨_,first,last⟩
    rw [executed.mp first]
    exact executed.mp last

theorem failed_at {slot seq assign phase e cursor prior}
    (ready : s.failure = none) (resolved : classify env slot = some (.iterate seq assign))
    (steps : Iterated seq ⟨.abrupt phase e,cursor,prior⟩) (tail : List Slot) (c : Cursor) :
    Trace env s (slot::tail)
      ⟨s.items ++ prior,s.alias || assign,⟨.abrupt phase e,cursor,prior⟩ :: s.runs,some e⟩ c :=
  executed.mpr (abrupt_prefix ready resolved steps tail)

theorem unique {xs u d} (left : Trace env s xs t c) (right : Trace env s xs u d) : t = u :=
  (trace_iff.mp left).deterministic (trace_iff.mp right)

end JsProof.Test262.SpreadScripts.SpreadFlow
