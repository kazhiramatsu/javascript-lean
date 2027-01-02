import FlowLinearQuery
import FlowTypedImmutableSpeciesFilter
import FlowTypedWindowPrepare
import FlowTypedRangeHooks

/-! Only filter calls its predicate before requesting the result.
Slice obtains the two argument values in order. Map requests the
current source length without making a callback. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableSpeciesFlow
open TypedImmutableSpecies (Event Method Memory point receiver plan answer filtered collected
  getter rangeOps query cut sliced Before requesting)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Immutable (World Access)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features Family)
variable {a : Snapshot} {e : Element} {op : Method} {w : World} {f : Factory}
  {h t : Memory} {u v : TypedImmutableSpecies.State} {n : Nat} {x y : Datum} {le : Bool}
  {xs ys : Column} {p : TypedImmutableSpecies.Program}
open TypedRangeComposition (port models)

def callable (v : Objects.Value) := decide (v = .object 9 ∨ v = .object 10)

def prepare (a : Snapshot) :=
  Flow.TypedWindows.prepare (port (fun _ => none) (TypedIntrinsic.dispatch getter) callable false)
    (receiver a) query

theorem prepared_iff :
    Trace (prepare a) (point {}) (.normal cut) (point sliced) ↔
      Objects.TypedArrays.Window.Prepared rangeOps (receiver a) query (point {})
        (.normal cut,point sliced) :=
  Flow.TypedWindows.prepare_iff (models (TypedIntrinsic.dispatches getter) _ callable false)

inductive Start (a : Snapshot) : Method → TypedImmutableSpecies.State → Nat → Prop where
  | filter {x y : Datum} : Filter a x y → Start a .filter (collected x) (collected x).kept.length
  | map {n : Nat} : Trace (fetch (receiver a).length .done) () n () → Start a .map {} n
  | slice : Trace (prepare a) (point {}) (.normal cut) (point sliced) →
      Start a .slice sliced cut.count

theorem start_iff : Start a op u n ↔ Before a op u n := by
  have read (j : Nat) : Trace (fetch (receiver a).length .done) () j () ↔
      (receiver a).length = some j := by
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read]
  constructor
  · intro ok
    cases ok with
    | map sz => exact .map ((read _).mp sz)
    | filter pred => exact .filter (filter_iff.mp pred)
    | slice cast => exact .slice (prepared_iff.mp cast)
  · intro ok
    cases ok with
    | map sz => exact .map ((read _).mpr sz)
    | filter pred => exact .filter (filter_iff.mpr pred)
    | slice cast => exact .slice (prepared_iff.mpr cast)

end JsProof.Test262.ImmutableSpeciesFlow
