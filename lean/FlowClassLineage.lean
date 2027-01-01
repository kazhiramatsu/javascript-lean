import FlowClassPrototypeWalk
import FlowClassBoxing
import ObjectLineage

/-! The ordinary prototype walk starts at the first parent. Object
    boxes its input whereas Reflect rejects a primitive. isPrototypeOf
    tests the argument before coercing the receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PrototypeGraph
open Objects (Heap ObjectId)
open Objects.Boxing (Realm)
open Linear (Code machine effect sequence effect_of_implements fetch)
variable {S : Type}

def contains (i want : ObjectId) : Code (Heap S) Bool :=
  .read fun h =>
  fetch (h.node i) fun o =>
  walk want o.prototype h.nodes.length

theorem contains_effect (i want) (h : Heap S) :
    effect (contains i want) h = (Objects.Lineage.contains h i want).map fun b => (b,h) := by
  rw [contains,effect,Objects.Lineage.contains]
  cases h.node i with
  | none => rfl
  | some o => exact effect_of_implements (walk_iff ..) _

def direct (i : ObjectId) : Code (Heap S) (Objects.Completion Objects.Value) :=
  .read fun h =>
  fetch (h.node i) fun o =>
  .done (.normal (Objects.Prototypes.encode o.prototype))

theorem direct_effect (i) (h : Heap S) :
    effect (direct i) h = Objects.Lineage.direct h i := by
  rw [direct,effect,Objects.Lineage.direct]
  cases h.node i <;> rfl

def reflectGet : Objects.Value → Code (Heap S) (Objects.Completion Objects.Value)
  | .object i => direct i
  | _ => .done .typeError

theorem reflectGet_effect (v) (h : Heap S) :
    effect (reflectGet v) h = Objects.Lineage.reflectGet h v := by
  cases v with
  | object => exact direct_effect ..
  | _ => rfl

def coerce (r : Realm S) (v : Objects.Value) : Code (Heap S) (Objects.Completion ObjectId) :=
  (ObjectWrapper.compile r .valueOf v).bind fun reply => .done reply.1

theorem coerce_effect (r : Realm S) (v h) :
    effect (coerce r v) h = Objects.Lineage.coerce r h v := by
  rw [coerce,sequence,ObjectWrapper.compiled,Objects.Lineage.coerce]
  cases Objects.Boxing.run r h .valueOf v <;> rfl

def objectGet (r : Realm S) (v : Objects.Value) : Code (Heap S) (Objects.Completion Objects.Value) :=
  ObjectEffect.next (coerce r v) direct

theorem object_effect (r : Realm S) (v h) :
    effect (objectGet r v) h = Objects.Lineage.objectGet r h v := by
  rw [objectGet,ObjectEffect.next,sequence,coerce_effect,Objects.Lineage.objectGet]
  cases Objects.Lineage.coerce r h v with
  | none => rfl
  | some pair =>
    rcases pair with ⟨c,t⟩
    cases c with
    | normal i => exact direct_effect i t
    | _ => rfl

def inherited (r : Realm S) (receiver : Objects.Value) :
    Objects.Value → Code (Heap S) (Objects.Completion Bool)
  | .object i =>
    ObjectEffect.next (coerce r receiver) fun j =>
    (contains i j).bind fun b => .done (.normal b)
  | _ => .done (.normal false)

theorem inherited_effect (r : Realm S) (receiver v h) :
    effect (inherited r receiver v) h = Objects.Lineage.isPrototypeOf r h receiver v := by
  cases v with
  | object i =>
    rw [inherited,ObjectEffect.next,sequence,coerce_effect,Objects.Lineage.isPrototypeOf]
    cases Objects.Lineage.coerce r h receiver with
    | none => rfl
    | some pair =>
      rcases pair with ⟨c,t⟩
      cases c with
      | normal j =>
        dsimp only [ObjectEffect.continueWith,Option.bind_eq_bind,Option.bind_some,
          Objects.Outcome.bind]
        rw [sequence,contains_effect]
        cases Objects.Lineage.contains t i j <;> rfl
      | _ => rfl
  | _ => rfl

end JsProof.Flow.PrototypeGraph
