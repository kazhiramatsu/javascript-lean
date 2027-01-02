import FlowResizeSliceSpecies
import FlowResizeSpanChange
import Test262TypedRABSpecies

/-! Forward the exact constructor arguments before resizing. A bad
constructor call exits before the buffer or the completion marker changes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSpecies (family selected marked completed factory superCall after)
open TypedRABSlice (current verdict output)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedResizeComposition (adjust adjust_iff)
variable {bytes : Nat} {d : Bool}
open Flow.Effect (Implements)

def superCtor (e : Element) (n : Nat) := returning 2 (.size n) (fresh e n) id

theorem super_iff {ctor args} :
    Implements machine (superCtor e n ctor args) (superCall e n bytes ctor args) :=
  returning_ok 2 (.size n) (fresh e n) id ctor args

def trigger (b : Block) (bytes : Nat) (value : Objects.Value) :
    Code TypedSpecies.Memory (Objects.Completion Objects.Value) :=
  (isolate b (adjust 0 bytes true)).bind fun r =>
    require (r.1 = true) <| .read fun h => .write (marked h) (.done (.normal value))

theorem trigger_iff (ok : Trace (adjust 0 bytes true) b true t) {value} :
    Implements machine (trigger b bytes value) (fun h => some (.normal value,marked h)) := by
  intro h out u
  rw [Flow.Linear.runs_iff,trigger,Flow.Linear.sequence,Flow.Linear.isolate_eq,
    Flow.Linear.trace_iff.mp ok]
  rfl

def build (e : Element) (n : Nat) (b : Block) (bytes : Nat) :
    Flow.TypedSpecies.Builder TypedSpecies.State Empty Empty := fun ctor args =>
  Flow.ObjectEffect.next (superCtor e n ctor args) (trigger b bytes)

theorem builder_iff (ok : Trace (adjust 0 bytes true) b true t) :
    Flow.TypedSpecies.ImplementsBuilder machine (factory e n b.size t.size) (build e n b bytes) := by
  intro ctor args
  exact Flow.ObjectEffect.chain (f := superCall e n b.size ctor args)
    (g := fun value h => some (.normal value,marked h)) super_iff (fun _ => trigger_iff ok)

end JsProof.Test262.ResizeSpecies
