import ObjectIteratorProxyFrom
import ObjectBoundForward
import Test262IteratorTrap
import Test262IteratorAdapt

/-! Fresh proxy targets for Iterator.from. The plain target has
arrow functions as own properties. The derived class defines
@@iterator and next on its prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelay
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell root data save)
open IteratorTrap (Graph observe wrap)
open IteratorShape (ordinaryFunction)
open IteratorAdapt (defineClass install instantiate)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open IteratorStream (iteratorKey)

inductive Mode where
  | bind (hasReturn : Bool)
  | relay
  deriving Repr, Lean.ToExpr

structure State where
  graph : Graph
  mode : Mode
  initial : Nat
  next : ObjectId
  identity : Option ObjectId
  leave : Option ObjectId

def plain (h : Memory) (hasReturn : Bool) :=
  let (next,t) := h.allocate ordinaryFunction
  let (ret,u) := if hasReturn then
      let (i,z) := t.allocate ordinaryFunction
      (some i,z)
    else (none,t)
  let properties := match ret with
    | none => []
    | some i => [(returnKey,Descriptor.fresh (.object i))]
  u.allocate {prototype := some root,properties := (nextKey,.fresh (.object next))::properties}

def derived (h : Memory) := do
  let (cls,t) ← defineClass h true
  let p ← IteratorShape.readPrototype t cls
  let proto ← t.node p
  let (u,_) := install t p proto true
  instantiate u cls true

def method (h : Memory) (i : ObjectId) (k : Key) : Option (Option ObjectId) := do
  match ← search h i k h.nodes.length with
  | some ⟨_,.data (.object fn) ..⟩ => return some fn
  | none => return none
  | _ => none

def setup (mode : Mode) (n : Nat) : Option (State × Memory) := do
  let (relay,h) := observe IteratorFrom.initial
  let (target,t) ← match mode with
    | .bind leave => some (plain h leave)
    | .relay => derived h
  let some next ← method t target nextKey | none
  let identity ← method t target iteratorKey
  let leave ← method t target returnKey
  let (g,u) := wrap relay t target
  return (⟨g,mode,n,next,identity,leave⟩,u)

-- Internal slot pairs are kept in the profile's heap-local method
-- table. The first component is the fetched function. The second
-- is the receiver of the trap lookup, not the receiver of the call.
def closeOver (h : Memory) (target receiver : ObjectId) : ObjectId × Memory :=
  let (id,t) := h.allocate ordinaryFunction
  let entry := IteratorTrace.Code.item target receiver
  (id,save t {(data t) with methods := (id,entry)::(data t).methods})

def binding (h : Memory) (id : ObjectId) : Option BoundForward.Binding := do
  let some (.item target receiver) := (data h).methods.lookup id | none
  return ⟨target,.object receiver,[]⟩

theorem captures (h : Memory) (fn owner : ObjectId) :
    let (id,t) := closeOver h fn owner
    h.node id = none ∧ binding t id = some ⟨fn,.object owner,[]⟩ := by
  refine ⟨h.allocate_fresh ordinaryFunction,?_⟩
  dsimp only [closeOver,binding,save,data,Heap.allocate,List.lookup]
  rw [show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]
  rfl

def newProxy (h : Memory) (c : IteratorTrap.Observer) : ObjectId × Memory :=
  let (i,t) := h.allocate {}
  (i,save t {(data t) with classes := [("relay",i),("target",c.outer)]})

def innerTarget (h : Memory) (i : ObjectId) : Option ObjectId := do
  let some id := (data h).classes.lookup "relay" | none
  if id == i then (data h).classes.lookup "target" else none

theorem inner_proxy (h : Memory) (c : IteratorTrap.Observer) :
    let (i,t) := newProxy h c
    h.node i = none ∧ innerTarget t i = some c.outer := by
  refine ⟨h.allocate_fresh {},?_⟩
  change (if h.nodes.length == h.nodes.length then some c.outer else none) = _
  exact ite_eq_left (show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _)

end JsProof.Test262.IteratorRelay
