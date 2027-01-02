import FlowClassOrdinaryGet
import FlowGeneratorMetaProbe
import FlowLinearComponent
import FlowLinearSnapshot
import FlowLinearOptional
import FlowDataViewEvents
import Test262BufferMeta

/-!
Use projection to run ordinary lookup on the metadata world's heap.
The species getter returns its actual receiver. Creation of a descriptor
object reads the slot and allocates a fresh holder without invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferMetaComposition
open Objects BufferMeta Flow.Linear
open GeneratorMeta (World V key flag Store)
open DataViewFlow (Trace)
variable {p : BufferMeta.Program} {h t : World} {i f : ObjectId} {q : Expected}
    {r : BufferMeta.Result} {strict helper : Bool}


def heap : Projection Store World :=
  projection World.heap (fun h t => {h with heap := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def fire : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty :=
  fun fn self args => .read fun store =>
    let out := invoke fn self args store
    .write out.2 (.done out.1)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire invoke := by
  intro fn self args h c t
  rw [runs_iff]; exact Iff.rfl

def read (i : ObjectId) (k : Key) (fuel : Nat) :=
  heap.lift id (Flow.OrdinaryAccess.get fire i k (.object i) fuel)

theorem read_eq (i : ObjectId) (k : Key) (fuel : Nat) (h : World) :
    effect (read i k fuel) h =
      (Objects.get invoke h.heap i k (.object i) fuel).map fun r => (r.1,{h with heap := r.2}) := by
  rw [read,lift_eq,implementation_eq (Flow.OrdinaryAccess.get_iff dispatches ..)]
  rfl

theorem after_read {A : Type} {i : ObjectId} {k : Key} {fuel : Nat}
    {cont : Objects.Completion V → Code World A}
    {result : Objects.Outcome Unit V → Option (A × World)}
    (same : ∀ c z, effect (cont c) {h with heap := z} = result (c,z)) :
    effect ((read i k fuel).bind cont) h =
      (Objects.get invoke h.heap i k (.object i) fuel >>= result) := by
  rw [sequence,read_eq]
  cases Objects.get invoke h.heap i k (.object i) fuel with
  | none => rfl
  | some pair => exact same pair.1 pair.2

def descriptor (i : ObjectId) (k : Key) : Code World ObjectId :=
  .read fun h => fetch (h.heap.node i) fun obj => fetch (obj.own k) fun
    | .accessor (some f) none e c =>
      GeneratorMetaComposition.fresh .plain {
        prototype := some GeneratorMeta.objectProto
        properties := [(key "get",.fresh (.object f)),(key "set",.fresh .undef),
          (key "enumerable",.fresh (flag e)),(key "configurable",.fresh (flag c))] }
    | _ => .blocked "getter descriptor required"

theorem descriptor_eq (i : ObjectId) (k : Key) (h : World) :
    effect (descriptor i k) h = BufferMeta.descriptor h i k := by
  rw [descriptor,effect,BufferMeta.descriptor]
  apply lookup_eq
  intro obj
  apply lookup_eq
  intro d
  cases d with
  | data => rfl
  | accessor g s => cases g <;> cases s <;> rfl

def accessor : Code World ObjectId :=
  (descriptor ctor species).bind fun i =>
    (read i (key "get") 1).bind fun
      | .normal (.object f) => .done f
      | _ => .blocked "missing getter function"

theorem accessor_eq (h : World) : effect accessor h = BufferMeta.accessor h := by
  rw [accessor,sequence,descriptor_eq,BufferMeta.accessor]
  apply continue_eq
  rintro ⟨i,t⟩
  apply after_read
  intro c z
  cases c with
  | normal v => cases v <;> rfl
  | _ => rfl

end JsProof.Test262.BufferMetaComposition
