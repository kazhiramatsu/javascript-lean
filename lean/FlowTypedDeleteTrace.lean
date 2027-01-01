import FlowTypedDeleteRemove
import Test262TypedArrayDeleteTrace

/-! Strictness changes the delete completion after the internal method
has returned a Boolean. Ordinary mutations and subsequent operations
use the same projected store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayDeleteComposition
open TypedArrayDelete
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {a : Snapshot} {h t : Store} {strict : Bool} {arg : Text}
variable {cmd : Instruction} {xs ys : List Instruction}

def command (a : Snapshot) (strict : Bool) (arg : Text) : Instruction → Code Store Unit
  | .change edit => TypedArrayOrdinaryComposition.command arg (edit.action arg)
  | .delete ref expected =>
    require (TypedArrayOrdinary.available (ref.get arg) = true) <|
      (remove a (ref.get arg)).bind fun removed =>
        require (completion strict removed = expected) (.done ())

theorem command_iff :
    Flow.Runs machine (command a strict arg cmd) h () t ↔ One a strict arg h cmd t := by
  cases cmd with
  | change edit =>
    rw [command,TypedArrayOrdinaryComposition.command_iff]
    constructor
    · exact fun ⟨ok,step⟩ => .change ok step
    · intro moved
      cases moved with
      | change ok step => exact ⟨ok,step⟩
  | delete ref expected =>
    rw [command,Flow.Linear.require_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨ok,removed,u,ran,last⟩
      obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp last
      cases done
      exact .delete ok (remove_iff.mp ran)
    · intro moved
      cases moved with
      | delete ok removed =>
        exact ⟨ok,_,_,remove_iff.mpr removed,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

def Trace (a : Snapshot) (strict : Bool) (arg : Text) (h : Store) (xs : List Instruction) (t : Store) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile (command a strict arg) xs) h)
    (Flow.VM.start (.done ()) t)

theorem trace_iff : Trace a strict arg h xs t ↔ History a strict arg h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · intro eq; cases eq; exact .nil
    · intro steps; cases steps; rfl
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,more⟩
      exact .cons (command_iff.mp first) (ih.mp more)
    · intro steps
      cases steps with
      | cons first more => exact ⟨_,command_iff.mpr first,ih.mpr more⟩

theorem append_iff :
    Trace a strict arg h (xs ++ ys) t ↔
    ∃ u, Trace a strict arg h xs u ∧ Trace a strict arg u ys t :=
  Flow.Series.trace_append

end JsProof.Test262.TypedArrayDeleteComposition
