import ObjectTypedOwnKeys
import ObjectArrayCreate

/-!
Reflect.ownKeys materializes its key list using CreateArrayFromList.
Keys are primitive strings or symbols. No user-visible string coercion
occurs on symbols. Position and length claims use actual array descriptors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Keys
open Values

def value : Key → Value
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def dense (keys : List Key) : Arrays.Slots := keys.map (fun k => some (value k))

theorem dense_slot (ks : List Key) (i : Nat) :
    Arrays.slot (dense ks) i = (position ks i).map value := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

def Plan.object (p : Plan) (proto : ObjectId) :=
  Arrays.build (some proto) p.expand.length (dense p.expand)

def Created (p : Plan) (proto : ObjectId) :=
  Arrays.literal (some proto) (dense p.expand) = some (p.object proto) ∧
  Arrays.lengthOf (p.object proto) = some (p.expand.length,true) ∧
  (p.object proto).prototype = some proto ∧
  (∀ i, i < Arrays.maxLength → (p.object proto).own (Assign.indexKey i) =
    ((p.get i).map value).map Descriptor.fresh)

theorem created {p : Plan} (bounded : p.expand.length ≤ Arrays.maxLength) (proto : ObjectId) :
    Created p proto := by
  have size : (dense p.expand).length = p.expand.length := List.length_map _
  have fits : (dense p.expand).length ≤ Arrays.maxLength := by rw [size];exact bounded
  refine ⟨?_,Arrays.build_length _ _ bounded,rfl,fun i small => ?_⟩
  · rw [Arrays.literal,ite_eq_left fits,size];rfl
  · rw [Plan.object,Arrays.build_slot _ _ fits small,dense_slot,Plan.project]

theorem installed {S : Type} (h : Heap S) (p : Plan) (proto : ObjectId) :
    let result := h.allocate (p.object proto)
    h.node result.1 = none ∧ result.2.node result.1 = some (p.object proto) ∧
      ∀ j o, h.node j = some o → result.2.node j = some o :=
  ⟨h.allocate_fresh _,h.node_allocate _,fun _ _ mem => Heap.allocate_preserves mem _⟩

end JsProof.Objects.TypedArrays.Keys
