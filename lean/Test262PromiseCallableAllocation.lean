import Test262PromiseCallableSyntax

/-!
CreateBuiltinFunction allocates an extensible object with Function.prototype as its parent and two hidden data properties, length followed by name. Its callable role has no construction method. Installing the other member of a pair preserves the first object and its role.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects
open GeneratorMeta (World fn functionProto key str num flag)

def layout (x : Origin) : Object := fn functionProto "" x.arity

def create (h : World) (x : Origin) := h.fresh .builtIn (layout x)

structure Resident (h : World) (id : ObjectId) (x : Origin) : Prop where
  role : h.role id = .builtIn
  own : h.heap.node id = some (layout x)

theorem created (h : World) (x : Origin) :
    Resident (create h x).2 (create h x).1 x := by
  constructor
  · change GeneratorMeta.slot h.heap.nodes.length
      ((h.heap.nodes.length,.builtIn)::h.slots) = .builtIn
    rw [GeneratorMeta.slot,ite_eq_left rfl]
  · exact h.heap.node_allocate _

theorem created_fresh (h : World) (x : Origin) :
    h.heap.node (create h x).1 = none := h.heap.allocate_fresh (layout x)

theorem created_helpers (h : World) (x : Origin) :
    (create h x).2.helpers = h.helpers := rfl

variable {h : World} {id : ObjectId} {x : Origin}

theorem Resident.distinct (r : Resident h id x) (y : Origin) : id ≠ (create h y).1 := by
  intro eq
  have hit := r.own
  rw [eq,created_fresh] at hit
  cases hit

theorem Resident.preserve (r : Resident h id x) (y : Origin) :
    Resident (create h y).2 id x := by
  constructor
  · change GeneratorMeta.slot id ((h.heap.nodes.length,.builtIn)::h.slots) = .builtIn
    have ne : id ≠ h.heap.nodes.length := r.distinct y
    rw [GeneratorMeta.slot,ite_eq_right ne]
    exact r.role
  · exact Heap.allocate_preserves r.own _

structure Pair where
  first : ObjectId
  second : ObjectId
  world : World
  deriving Repr

def createPair (h : World) (a b : Origin) : Pair :=
  let (i,t) := create h a
  let (j,u) := create t b
  ⟨i,j,u⟩

theorem two (h : World) (a b : Origin) :
    let pair := createPair h a b
    pair.first ≠ pair.second ∧ Resident pair.world pair.first a ∧
      Resident pair.world pair.second b ∧ pair.world.helpers = h.helpers :=
  ⟨(created h a).distinct b,(created h a).preserve b,created (create h a).2 b,rfl⟩

def Pair.select (p : Pair) (right : Bool) := if right then p.second else p.first

theorem selected (h : World) (family : Bool → Origin) (reject : Bool) :
    let pair := createPair h (family false) (family true)
    Resident pair.world (pair.select reject) (family reject) := by
  obtain ⟨_,first,second,_⟩ := two h (family false) (family true)
  cases reject with
  | false => exact first
  | true => exact second

theorem metadata (x : Origin) :
    (layout x).extensible = true ∧
    (layout x).prototype = some functionProto ∧
    (layout x).creationOrder = [key "length",key "name"] ∧
    (layout x).own (key "length") = some (.data (num x.arity) false false true) ∧
    (layout x).own (key "name") = some (.data (str "") false false true) ∧
    (layout x).own (key "prototype") = none ∧
    ProxyCreate.ordered (layout x).creationOrder = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Resident.identity (r : Resident h id x) :
    (h.role id).callable = true ∧ (h.role id).constructible = false ∧
    h.parent id = some (.object functionProto) ∧ h.has id (key "prototype") = some false := by
  rw [r.role,World.parent,World.has,r.role,r.own]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.PromiseCallable
