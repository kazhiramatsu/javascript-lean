import Test262GeneratorMetaRealm
import Test262FunctionOriginChain

/-!
The callee's realm owns an intrinsic generator prototype and an
intrinsic generator-function prototype for each of the two families.
Only the first prototype link is observed on each. A fresh callable
has its own writable, non-enumerable and non-configurable prototype
property. Its original value is distinct from all fallback prototypes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGenEnter
open Objects
open FunctionOrigin (Chain RealmOf realm_iff)
open GeneratorMeta (V Store key fn link)

inductive Family where
  | sync | asyn
  deriving DecidableEq, Lean.ToExpr

structure Factory where
  family : Family
  foreign : Bool
  name : String
  deriving DecidableEq, Lean.ToExpr

def Factory.origin (g : Factory) : Nat := if g.foreign then 1 else 0

def Factory.source (g : Factory) : Chain := .root g.name g.origin

def intrinsic (family : Family) (r : Nat) : ObjectId :=
  r + r + (if family = .asyn then 1 else 0)

def Factory.defaultProto (g : Factory) : ObjectId := intrinsic g.family g.origin

/-- Object-valued slots skip GetFunctionRealm. The primitive branch
includes Symbols. The realm belongs to the callee. -/
def fromConstructor (k : Family) (target : Chain) : V → ObjectId
  | .object id => id
  | _ => intrinsic k target.realm

theorem from_object (k target id) :
    fromConstructor k target (.object id) = id := rfl

theorem callee_realm (k : Family) {target : Chain} {r}
    (origin : RealmOf target r) :
    (∀ d, fromConstructor k target (.primitive d) = intrinsic k r) ∧
    (∀ s, fromConstructor k target (.symbol s) = intrinsic k r) := by
  rw [← realm_iff.mpr origin]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem disjoint (kind : Family) (foreign : Bool) (name : String) :
    (Factory.mk kind foreign name).defaultProto ≠
      (Factory.mk kind (!foreign) name).defaultProto ∧
    (Factory.mk .sync foreign name).defaultProto ≠
      (Factory.mk .asyn foreign name).defaultProto := by
  cases kind <;> cases foreign <;> constructor <;> intro h <;> cases h

/-- Four fallback prototypes, then the four generator-function
prototypes. Their own intrinsic methods are unobserved. -/
def originals : ObjectId := 8
def functionId : ObjectId := 9
def protoKey := key "prototype"

def Factory.ownObject (g : Factory) : Object := {prototype := some g.defaultProto}

def Factory.callable (g : Factory) : Object :=
  fn (4 + g.defaultProto) g.name 0 [link originals true]

def Factory.create (g : Factory) : Store :=
  ⟨[{},{},{},{},{},{},{},{},g.ownObject,g.callable],()⟩

def Writable (h : Store) (v : V) : Prop :=
  ∃ o, h.node functionId = some o ∧ o.own protoKey = some (.data v true false false)

def saved (h : Store) : Option V := do
  let o ← h.node functionId
  let .data v _ _ _ ← o.own protoKey | none
  return v

def observed (h : Store) (i : ObjectId) : Option ObjectId := do
  let o ← h.node i
  o.prototype

def parentOfSaved (h : Store) : Option ObjectId := do
  let .object p ← saved h | none
  observed h p

def setPrototype (h : Store) (v : V) : Option Store := do
  let o ← h.node functionId
  let .data _ true false false ← o.own protoKey | none
  return h.setNode functionId (o.put protoKey (.data v true false false))

theorem fresh (g : Factory) : Writable g.create (.object originals) ∧
    g.create.node originals = some g.ownObject ∧ saved g.create = some (.object originals) ∧
    parentOfSaved g.create = some g.defaultProto ∧ g.defaultProto ≠ originals := by
  refine ⟨⟨g.callable,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  obtain ⟨k,f,n⟩ := g
  cases k <;> cases f <;> intro eq <;> cases eq

theorem Writable.read {h v} (live : Writable h v) : saved h = some v := by
  obtain ⟨o,node,slot⟩ := live
  unfold saved
  rw [node]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [slot]
  rfl

theorem Writable.replace {h v} (live : Writable h v) (x : V) :
    ∃ t, setPrototype h x = some t ∧ Writable t x ∧
      t.nodes.length = h.nodes.length ∧
      ∀ i, i ≠ functionId → t.node i = h.node i := by
  obtain ⟨o,node,slot⟩ := live
  let n := o.put protoKey (.data x true false false)
  refine ⟨h.setNode functionId n,?_,⟨n,Heap.node_setNode node n,Object.own_put ..⟩,?_,
    fun _ ne => Heap.node_setNode_other h ne n⟩
  · unfold setPrototype
    rw [node]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [slot]
    rfl
  · exact List.length_set ..

end JsProof.Test262.AsyncGenEnter
