import Test262SpeciesPropertyCheck

/-! Ordinary function construction with an additional local binding
for constructors that explicitly return new Array(0). The original this
allocation is retained in both paths. The length argument is recorded
even when the source does not read it. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace JsProof.Test262.SpeciesProperties
open Objects

def closure (h : Realm) (arity : Nat) : ObjectId × Realm :=
  let fn := SpeciesScripts.routine ArrayScripts.functionProto arity
  let (id,t) := h.allocate fn
  let (proto,u) := t.allocate (SpeciesScripts.plainObject.put ArraySpecies.ctorKey
    (SpeciesScripts.ctorDescriptor id))
  (id,u.setNode id (fn.put SpeciesScripts.prototypeKey (.data (.object proto) true false false)))

def objectPrototype (h : Realm) (id : ObjectId) : Option ObjectId := do
  let fn ← h.node id
  let some (.data (.object proto) ..) := fn.own SpeciesScripts.prototypeKey | none
  return proto

def beginCall (h : Realm) (id proto size : Nat) : ObjectId × Realm :=
  let (self,t) := h.allocate {prototype := some proto}
  (self,SpeciesScripts.note t id (.object self) [SpeciesScripts.index size])

def target (c : Constructor) (self : ObjectId) (h : Realm) : Option (ObjectId × Realm) := do
  match c.returnedArray with
  | none => return (self,h)
  | some _ =>
    let array ← Arrays.construct (some ArrayScripts.arrayProto) [SpeciesScripts.index 0]
    let (id,t) := h.allocate array
    return (id,SpeciesScripts.mark t id)

def construct (c : Constructor) (h : Realm) (id size : Nat) : Option (Outcome State ObjectId) := do
  let proto ← objectPrototype h id
  let (self,t) := beginCall h id proto size
  let (obj,u) ← target c self t
  return (.normal obj,← install u obj c)

variable {c : Constructor} {h t : Realm} {id proto size : Nat} {result : Outcome State ObjectId}

theorem fresh_receiver (h : Realm) (id proto size : Nat) :
    h.node (beginCall h id proto size).1 = none ∧
    (beginCall h id proto size).2.node (beginCall h id proto size).1 =
      some {prototype := some proto} ∧
    (beginCall h id proto size).2.extra.calls =
      (id,.object (beginCall h id proto size).1,[SpeciesScripts.index size]) :: h.extra.calls :=
  ⟨h.allocate_fresh {prototype := some proto},h.node_allocate _,rfl⟩

theorem explicit_array (yes : c.returnedArray = some name) (self : ObjectId) (h : Realm) :
    ∃ id t array, target c self h = some (id,t) ∧ h.node id = none ∧
      t.node id = some array ∧ id ∈ t.extra.arrays ∧
      Arrays.Constructs (some ArrayScripts.arrayProto) [SpeciesScripts.index 0] (some array) := by
  let array := Arrays.build (some ArrayScripts.arrayProto) 0 []
  rw [target,yes]
  refine ⟨(h.allocate array).1,SpeciesScripts.mark (h.allocate array).2 (h.allocate array).1,
    array,rfl,h.allocate_fresh array,h.node_allocate array,.head _,Arrays.construct_iff.mp ?_⟩
  rfl

def Constructs (c : Constructor) (h : Realm) (id size : Nat) (result : Outcome State ObjectId) : Prop :=
  ∃ proto self t obj u final,
    objectPrototype h id = some proto ∧ beginCall h id proto size = (self,t) ∧
    target c self t = some (obj,u) ∧ Installed u obj c final ∧ result = (.normal obj,final)

theorem construct_iff : construct c h id size = some result ↔ Constructs c h id size result := by
  constructor
  · intro ok
    obtain ⟨proto,found,rest⟩ := Assign.bind_some_iff.mp ok
    cases first : beginCall h id proto size with
    | mk self next =>
      dsimp only at rest
      rw [first] at rest
      obtain ⟨⟨obj,u⟩,ready,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨after,installed,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨_,_,_,_,_,_,found,first,ready,install_iff.mp installed,rfl⟩
  · rintro ⟨proto,self,next,obj,u,final,found,first,ready,installed,rfl⟩
    rw [construct,found]
    dsimp only [Bind.bind,Option.bind]
    rw [first]
    dsimp only
    rw [ready]
    dsimp only
    rw [install_iff.mpr installed]
    rfl

end JsProof.Test262.SpeciesProperties
