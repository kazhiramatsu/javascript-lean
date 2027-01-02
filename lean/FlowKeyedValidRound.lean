import FlowKeyedConsume
import ObjectKeyedRoundTrip

/-!
One method call is followed by a normal-completion and exact result
check. Every prefix exports its table, including holes left by delete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}


def action (reg : Registered) (kind : Keyed.Kind) (id : ObjectId) (q : Action) :
    Code Table Unit :=
  (KeyedMethods.method reg kind id q.1).bind fun r =>
    Flow.Linear.require (r = .normal q.2) (.done ())

theorem action_iff : Trace (action reg kind id q) xs () ys ↔
    Keyed.Executes reg kind id xs q.1 ⟨.normal q.2,ys⟩ := by
  rw [action,KeyedSchedule.joined]
  constructor
  · rintro ⟨c,t,ran,seen⟩
    obtain ⟨rfl,done⟩ := KeyedSchedule.checked.mp seen
    cases (KeyedSchedule.finish.mp done).2
    exact KeyedMethods.method_iff.mp ran
  · intro did
    exact ⟨_,_,KeyedMethods.method_iff.mpr did,
      KeyedSchedule.checked.mpr ⟨rfl,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩⟩

def actions (reg : Registered) (kind : Keyed.Kind) (id : ObjectId) :=
  KeyedSchedule.schedule (action reg kind id)

theorem actions_iff :
    Trace (actions reg kind id qs) xs () ys ↔ Keyed.RoundTrip.Trace reg kind id xs qs ys := by
  induction qs generalizing xs with
  | nil =>
    constructor
    · intro ok;cases (KeyedSchedule.finish.mp ok).2;exact .done
    · intro did;cases did;exact KeyedSchedule.finish.mpr ⟨rfl,rfl⟩
  | cons q rest ih =>
    change Trace ((action reg kind id q).bind fun _ => actions reg kind id rest) xs () ys ↔ _
    rw [KeyedSchedule.joined]
    cases q with
    | mk req v =>
      constructor
      · rintro ⟨⟨⟩,_,one,tail⟩;exact .next (action_iff.mp one) (ih.mp tail)
      · intro did
        cases did with
        | next one tail => exact ⟨(),_,action_iff.mpr one,ih.mpr tail⟩

theorem actions_append :
    Trace (actions reg kind id (qs ++ more)) xs () ys ↔
      ∃ mid, Trace (actions reg kind id qs) xs () mid ∧ Trace (actions reg kind id more) mid () ys :=
  KeyedSchedule.append

end JsProof.Test262.KeyedValidComposition
