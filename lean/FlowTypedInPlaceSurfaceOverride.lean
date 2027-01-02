import Test262TypedInPlaceSurface
import FlowTypedSortQueries
import FlowTypedSetStoreHistory
import FlowTypedArrayMember
import FlowClassOrdinarySet
import FlowClassLinearFallback

/-! Install and test the toString override separately from sort. The
control takes the observable fallback path, even though the sort itself
uses only keys of primitive numeric values. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurfaceComposition
open TypedInPlaceSurface
open TypedArrayFamily (Family Factory Features)
open Objects (Calls Heap Key)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {family : Family} {e : Element} {f : Factory} {le : Bool} {i j n : Nat}
  {s t : Objects.DataViews.History} {w : Witness} {v : Fields} {x : Datum} {xs ys : Column}
open TypedIntrinsic (dispatch dispatches)
open TypedSetStoreComposition (assertResult assert_iff)
open Flow.Linear (effect_of_implements effect sequence)
open TypedInPlaceSurface.Override (site member fn before after call fallback)
open Objects.TypedArrays.Order (Query)

def write {S : Type} (hook : Calls S) (id : Nat) (k : Key) (x : Objects.Value) (fuel : Nat) :=
  assertResult (Flow.OrdinaryAccess.set (dispatch hook) id k x (.object id) fuel) (.normal true)

theorem write_iff {S : Type} {hook : Calls S} {id fuel : Nat} {k : Key} {x : Objects.Value}
    {h u : Heap S} : Trace (write hook id k x fuel) h () u ↔
    Objects.Set hook h id k x (.object id) fuel (.normal true,u) := by
  rw [write,assert_iff,Trace,Flow.VM.execution_iff,Objects.set_iff,
    Flow.OrdinaryAccess.set_iff (dispatches hook)]

def get (family : Family) (v : Objects.Value) :=
  Flow.OrdinaryAccess.get (dispatch call) (site family) member v 2

theorem get_effect (family : Family) (v h) :
    effect (get family v) h = Objects.get call h (site family) member v 2 :=
  effect_of_implements (Flow.OrdinaryAccess.get_iff (dispatches call) ..) h

def conversion (family : Family) (q : Query) : Code Override.State Bool :=
  (get family q.1).bind fun
    | .normal (.object id) => (dispatch call id q.1 []).bind fun _ => .done false
    | _ => .blocked "conversion method not returned"

theorem converts (family : Family) :
    Flow.TypedSortQueries.Implements (conversion family) (fallback family) := by
  intro h q
  rw [conversion,sequence,get_effect,fallback]
  cases Objects.get call h (site family) member q.1 2 with
  | none => rfl
  | some pair =>
    rcases pair with ⟨out,t⟩
    cases out with
    | normal v =>
      cases v with
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence]
        rfl
      | _ => rfl
    | _ => rfl

def Altered (family : Family) :=
  Trace (write call (site family) member (.object fn) 2) before () (after family) ∧
  (∀ value, Trace (get family value) (after family) (.normal (.object fn)) (after family)) ∧
  (after family).extra = false ∧
  ∀ q, Trace (conversion family q) (after family) false {after family with extra:=true}

theorem altered_iff : Altered family ↔ Override.Installed family := by
  rw [Altered,write_iff]
  constructor
  · rintro ⟨changed,observed,intact,control⟩
    refine ⟨changed,?_,intact,?_⟩
    · intro value
      rw [Objects.get_iff,← get_effect]
      exact Flow.Linear.trace_iff.mp (observed value)
    · intro q
      rw [← converts family]
      exact Flow.Linear.trace_iff.mp (control q)
  · intro old
    refine ⟨old.changed,?_,old.untouched,?_⟩
    · intro value
      rw [Trace,Flow.Linear.trace_iff,get_effect]
      exact Objects.get_iff.mp (old.observable value)
    · intro q
      rw [Trace,Flow.Linear.trace_iff,converts family]
      exact old.control q

end JsProof.Test262.TypedInPlaceSurfaceComposition
