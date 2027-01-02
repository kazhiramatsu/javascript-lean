import FlowLinearOptional
import FlowTypedImmutableResume
import FlowLinearGuard
import FlowDataViewEvents
import Test262TypedImmutableCreate

/-! Reenter the ordinary getter for the length and record the
constructor call before transferring control to the lock check.
An indexed store is unreachable on the supported failure paths. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableCreateFlow
open TypedImmutableCreate (IteratorData State Memory Event operations start destination
  point one pair exhausted via ofItems clear)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (Context Frame)
open Objects.TypedArrays.Immutable.Machine (Pending)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
variable {ctx : Context} {h t : Memory} {d : IteratorData} {e : Element} {out : Pending State}
  {events : Column} {q : Frame} {p : TypedImmutableCreate.Program}
open Objects.ArraySearch (toLength truncate)
open TypedImmutableCreate (lengthOf log)
open Flow.TypedSequence (Models Port)
open Objects.Assign (lengthKey)

def size (d : IteratorData) (e : Element) (i : Nat) : Code Memory (Objects.Completion Nat) :=
  (Flow.TypedSequence.get (operations d (destination e) e).hooks i lengthKey).bind fun
    | .normal (.primitive (.number n)) => .done (.normal (toLength (truncate n)))
    | .normal _ => .blocked "numeric length required"
    | .typeError => .done .typeError
    | .throwValue x => .done (.throwValue x)

theorem size_effect (d : IteratorData) (e : Element) (i : Nat) (h : Memory) :
    effect (size d e i) h = lengthOf d h i := by
  rw [size,Flow.Linear.sequence,Flow.TypedSequence.get_effect,lengthOf]
  apply Flow.Linear.continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal v =>
    cases v with
    | primitive x => cases x <;> rfl
    | _ => rfl
  | _ => rfl

def port (d : IteratorData) (e : Element) : Port State where
  length := size d e
  construct i args := Flow.Linear.require (i = 4) <| .read fun h =>
    .write (log h (.construct args)) (.done (.normal (.object 3)))
  put _ _ _ := .blocked "write before validation"

theorem models (d : IteratorData) (e : Element) :
    Models (port d e) (operations d (destination e) e) := by
  refine ⟨size_effect d e,?_,fun _ _ _ _ => rfl⟩
  intro i xs h
  dsimp only [port,operations]
  rw [Flow.Linear.require]
  split <;> rfl

end JsProof.Test262.ImmutableCreateFlow
