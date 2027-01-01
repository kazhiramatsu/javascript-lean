import FlowTypedSpeciesSelect
import FlowClassOrdinarySet
import FlowDataViewEvents
import FlowLinearSnapshot
import FlowLinearStore
import Test262BufferSpecies

/-!
The species constructor is selected from the current prototype
chain. Its getter is called with the actual receiver. Assignments
to the constructor or species key run ordinary [[Set]] and require
its successful completion before proceeding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSpeciesComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSpecies
open DataViewFlow (Trace)
variable {p : BufferSpecies.Program} {h t u : Slice.Store} {k : Place} {v : Objects.Value}
  {s strict : Bool} {length : Nat} {w : Window} {body : Body} {result : Slice.Result}
  {xs ys : List Action} {log : List Slice.Result}


def fire : Flow.OrdinaryAccess.Dispatcher (Option ObjectId) Empty Empty :=
  fun id self args => Flow.ObjectEffect.lift fun h => some (getter id self args h)

theorem models : Flow.OrdinaryAccess.Dispatches machine fire getter :=
  fun _ _ _ => Flow.ObjectEffect.atomic _

def select : Code Store (Objects.Completion ObjectId) :=
  Flow.SpeciesSelection.select ops fire 0

theorem select_eq (h : Store) :
    effect select h = SpeciesConstructor.run ops h 0 :=
  implementation_eq (Flow.SpeciesSelection.select_iff (ops := ops) models 0) h

theorem selected {reply : Objects.Completion ObjectId} :
    Trace select h reply t ↔ SpeciesConstructor.Selected ops h 0 (reply,t) := by
  rw [Trace,trace_iff,select_eq,SpeciesConstructor.run_iff]

def assign (key : Place) (v : Objects.Value) : Code Store Unit :=
  (Flow.OrdinaryAccess.set fire key.base key.key v (.object key.base) 4).bind fun
    | .normal true => .done ()
    | _ => .blocked "invalid buffer property write"

theorem assign_eq (key : Place) (v : Objects.Value) (h : Store) :
    Flow.Linear.store (assign key v) h = put key v h := by
  rw [assign,store_bind,implementation_eq
    (Flow.OrdinaryAccess.set_iff models key.base key.key v (.object key.base) 4),put]
  cases Objects.set getter h key.base key.key v (.object key.base) 4 with
  | none => rfl
  | some pair =>
    obtain ⟨reply,t⟩ := pair
    cases reply with
    | normal flag => cases flag <;> rfl
    | _ => rfl

theorem assigned :
    Trace (assign k v) h () t ↔ Wrote k v h t := by
  rw [Trace,store_trace,assign_eq,put_iff]

end JsProof.Test262.BufferSpeciesComposition
