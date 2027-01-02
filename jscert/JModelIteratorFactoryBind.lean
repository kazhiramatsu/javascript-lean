import JModelIteratorDenseArguments
import JModelIteratorInputsGetter
import FlowBindProfile
import Test262IteratorBinding

/-!
The captured method, receiver and one argument are separate from the eventual actual argument list. The shared bind machine allocates first, reads length and name, then exposes the completed wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFactories
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom hooks context)
open IteratorPlan (Apply iterProto)
open Test262.IteratorBinding (Bound bindId bindKey)
open IteratorApply (dispatch dispatch_iff)
open IteratorDense (value value_iff)
variable {a : Apply} {s u z : IteratorApply.Env} {v : V} {b : Bound}
  {short wanted exactSlot : Bool} {x y : Atom} {ex : Option Bool}
def expand : Flow.Expansion Memory Flow.Forward.Profile.Call Flow.Reply :=
  Flow.Forward.Profile.expand fun h i self args => some (hooks.call i self args h)

def Metadata (h : Memory) (m : Method) (b : Bound) :=
  Flow.VM.Trace expand
    (Flow.VM.start (Flow.Binding.create (Flow.Binding.Profile.ops hooks.call) m.id 1) h)
    (Flow.VM.start (.done (Flow.Observation.exit id (.normal b.id))) b.heap)

theorem metadata_iff : Metadata h m b ↔
    BoundMetadata.bind hooks.call m.id 1 h = some (.normal b.id,b.heap) :=
  Flow.Binding.Profile.trace_iff

theorem metadata_bound : Metadata h m b ↔
    BoundMetadata.Bound hooks.call m.id 1 h (.normal b.id,b.heap) :=
  metadata_iff.trans BoundMetadata.bind_iff

theorem fresh (plan : Metadata h m b) : b.id = h.nodes.length :=
  (BoundMetadata.normal (metadata_bound.mp plan)).1

def inspect (fixed : Bool) (h : Memory) (i : ObjectId) (m : Method) :=
  if fixed then Ends (IteratorInputVM.slot i m) h () h
  else IteratorInputVM.access hooks.call i m h

theorem resolve : inspect true h i m ↔ IteratorInputs.intrinsicAt h i m = true := by
  change Ends _ _ _ _ ↔ _
  rw [IteratorInputVM.slot_iff,and_iff_left rfl,IteratorInputs.intrinsicAt,decide_eq_true_iff]

theorem found : inspect false h i m ↔ IteratorInputs.Lookup h i m :=
  IteratorApply.read_iff

theorem accepts (hit : inspect true h i m) : inspect false h i m :=
  (IteratorInputVM.slot_get hooks.call hit).1

theorem getter_gap : ∃ h i m, inspect false h i m ∧ ¬inspect true h i m :=
  ⟨IteratorInputVM.Getter.state,1,.drop,IteratorInputVM.Getter.dynamic,IteratorInputVM.Getter.no_static⟩

def bindSlot (m : Method) : Code Memory Unit :=
  .read fun h => insist (decide (staticRead h m.id bindKey = some (.object bindId))) (.done ())

theorem bind_slot_iff :
    Ends (bindSlot m) h () h ↔ staticRead h m.id bindKey = some (.object bindId) := by
  rw [bindSlot,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,relation,
    Flow.Runs.done_iff,decide_eq_true_iff,and_iff_left ⟨rfl,rfl⟩]

def Pair (fixed : Bool) (h : Memory) (m : Method) :=
  inspect fixed h iterProto m ∧
    if fixed then Ends (bindSlot m) h () h
    else IteratorApply.Read hooks.call h m.id bindKey (.object bindId)

theorem relax (ok : Pair true h m) : Pair false h m :=
  ⟨accepts ok.1,IteratorApply.read_iff.mpr (IteratorPlan.static_get (bind_slot_iff.mp ok.2) _)⟩

end JsProof.JSCert.Registered.IteratorFactories
