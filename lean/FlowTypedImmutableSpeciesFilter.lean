import FlowTypedCallbackTrace
import FlowDataViewEvents
import FlowLinearOptional
import FlowLinearFetch
import Test262TypedImmutableSpecies

/-! Filter invokes the callback before selecting the destination.
The callback decodes its actual invocation and logs the numeric
index. The inherited traversal supplies the retained values. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableSpeciesFlow
open TypedImmutableSpecies (State Event Method Memory point receiver plan answer filtered collected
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
  {h t : Memory} {u v : State} {n : Nat} {x y : Datum} {le : Bool}
  {xs ys : Column} {p : TypedImmutableSpecies.Program}
open Objects.ArrayCallback (Invocation)
open TypedImmutableSpecies (visit log)
open Flow.Callback.Typed (Supports)
open GeneratorMeta (V)

def call (ix : Datum) : Code Memory (Objects.Completion V) :=
  fetch (answer ix) fun (i,keep) => .read fun h =>
    .write {h with extra := log h.extra (.visit i)} (.done (.normal (Objects.ArrayCallback.boolean keep)))

def body : Flow.Callback.Entry.Body TypedImmutableSpecies.State Unit := fun _ arg =>
  .action (fun h => visit h arg) "unsupported filter call"

theorem body_eq (arg : Objects.ArrayCallback.Invocation) (h : Memory) : effect (body () arg) h = visit h arg :=
  Flow.Linear.action _ _ _

theorem called (v : Objects.Value) (ix : Datum) (h : Memory) :
    effect (body () ⟨.object 13,.primitive .undef,[v,.primitive ix,.object 0]⟩) h = effect (call ix) h := by
  rw [body_eq,call,Flow.Linear.lookup]
  change ((answer ix).bind fun result => some (Objects.Completion.normal (Objects.ArrayCallback.boolean result.2),{h with extra := log h.extra (.visit result.1)})) = _
  cases answer ix with
  | none => rfl
  | some p => cases p; rfl

def read (a : Snapshot) : Flow.Callback.Typed.Read TypedImmutableSpecies.State :=
  fun _ i => some (a.value i)

theorem supported (a : Snapshot) : Supports body () (read a) (plan a) :=
  ⟨fun _ _ _ => rfl,body_eq⟩

def Filter (a : Snapshot) (x y : Datum) :=
  Flow.Callback.Typed.Trace body () (read a) (plan a) (point {}) (filtered x y)

theorem filter_iff : Filter a x y ↔ Objects.TypedArrays.Callback.Traversal
    (plan a) (point {}) (plan a).loop.begin 0 (filtered x y) :=
  Flow.Callback.Typed.trace_iff (supported a)

end JsProof.Test262.ImmutableSpeciesFlow
