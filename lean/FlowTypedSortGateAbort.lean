import Test262TypedSortGate
import FlowLinear
import FlowTypedCallbackInit

/-! The comparator's counter advances before the throw test. When
throwing, retain the attempted argument pair, return immediately,
and do not call the continuation for the rest of the schedule. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGateComposition
open TypedSortGate
open TypedArrayFamily (Factory Features)
open Objects.TypedArrays (Element Capacity)
open TypedArrayStates (Layout target)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le copy : Bool} {l : Layout} {c : Capacity}
  {n : Nat} {xs : Column} {x : Candidate} {p : TypedSortGate.Program}
open Objects.TypedArrays.Order (Query Allowed)
open Objects.TypedArrays.Order.Abort (run Invocation issue Result)
open Flow.Linear (effect sequence)
variable {qs tail : List Query} {q : Query} {id start : Nat} {out : Objects.TypedArrays.Order.Abort.Result}

abbrev Reply := List Invocation × Objects.TypedArrays.Order.Abort.Completion

def compare (id : Nat) : List Query → Code Nat Reply
  | [] => .done ([],.normal)
  | q::qs =>
    .read fun before =>
    .write (before+1) <|
      if before+1 = id then .done ([issue q],.testError)
      else (compare id qs).bind fun next => .done (issue q :: next.1,next.2)

theorem compared (id start : Nat) (qs : List Query) :
    effect (compare id qs) start =
    some (((run id start qs).history,(run id start qs).completion),(run id start qs).called) := by
  induction qs generalizing start with
  | nil => rfl
  | cons q qs ih =>
    rw [compare,effect,effect,run]
    by_cases eq : start+1 = id
    · rw [ite_eq_left eq,ite_eq_left eq]; rfl
    · rw [ite_eq_right eq,ite_eq_right eq,sequence,ih]; rfl

def Outcome (id start : Nat) (qs : List Query) (out : Objects.TypedArrays.Order.Abort.Result) :=
  Trace (compare id qs) start (out.history,out.completion) out.called

theorem outcome_iff : Outcome id start qs out ↔ run id start qs = out := by
  rw [Outcome,Trace,Flow.Linear.trace_iff,compared]
  cases out
  cases run id start qs
  exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem first_only : Outcome 1 0 (q::tail) ⟨1,[issue q],.testError⟩ :=
  outcome_iff.mpr rfl

def Bounded (xs : Column) (limit : Nat) :=
  ∀ qs, Allowed xs qs →
    ∃ out, Outcome 1 0 qs out ∧ out.called ≤ limit ∧
      ((qs = [] ∧ out = ⟨0,[],.normal⟩) ∨ ∃ q tail, qs = q::tail ∧
        q.1 ∈ xs.map Objects.Value.primitive ∧ q.2 ∈ xs.map Objects.Value.primitive ∧
        out = ⟨1,[issue q],.testError⟩)

theorem bounded_iff : Bounded xs n ↔ Stopped xs n := by
  constructor
  · intro all qs legal
    obtain ⟨out,act,ok⟩ := all qs legal
    obtain rfl := outcome_iff.mp act
    exact ok
  · intro old qs legal
    exact ⟨_,outcome_iff.mpr rfl,old qs legal⟩

end JsProof.Test262.TypedSortGateComposition
