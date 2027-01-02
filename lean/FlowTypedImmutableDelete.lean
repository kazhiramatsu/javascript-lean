import FlowTypedImmutableOwn
import FlowTypedDeleteRemove
import FlowTypedOwnEnumerate

/-! Enumerate a fresh typed array and project one of its keys.
Changing the immutability bit changes attributes, yet the numeric
branch of deletion consults presence alone. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableProbe
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {d : Option Descriptor} {i : Nat}
open TypedArrayOrdinary (Store)
open TypedArrayDelete (removeAt)
open Objects.TypedArrays.Keys (plan position)
open Objects.Assign (indexKey)

def enumerate (a : Snapshot) (i : Nat) : Code Unit Key :=
  (Flow.TypedOwn.keys a.record {}).bind fun keys => fetch (position keys i) .done

theorem enumerate_iff :
    Trace (enumerate a i) () k () ↔ position (plan a.record {}).expand i = some k := by
  rw [Trace, Flow.Linear.Query.trace, enumerate, Flow.Linear.Query.bind,
    Flow.TypedOwn.keys_eq, Option.bind_eq_bind]
  change eval (fetch (position (plan a.record {}).expand i) .done) = some k ↔ _
  rw [Flow.Linear.Query.read]

theorem remove_iff {s t : Store} {ok : Bool} :
    Trace (TypedArrayDeleteComposition.remove a k) s ok t ↔
      removeAt (TypedImmutableIndex.descriptor lock a) s k = some (ok,t) := by
  rw [Trace, Flow.Linear.trace_iff, TypedArrayDeleteComposition.remove_eq, removeAt, removeAt]
  cases route k with
  | none => rfl
  | some tag =>
    cases tag with
    | ordinary => rfl
    | numeric n =>
      change some ((a.descriptor n).isNone,s) = _ ↔
        some ((TypedImmutableIndex.descriptor lock a n).isNone,s) = _
      rw [Snapshot.descriptor, TypedImmutableIndex.descriptor]
      cases locate a.record n <;> rfl

end JsProof.Test262.ImmutableProbe
