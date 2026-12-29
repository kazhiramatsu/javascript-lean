import ObjectIteratorBrandCheck
import ObjectIteratorIndexedData
import ObjectLineage
import Test262IteratorRealmResult
import Test262IteratorConsumer

/-! A single-realm projection with separate generator and iterator
helper prototypes. Generator objects inherit first from the prototype
of their generator function and then from %GeneratorPrototype%. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorCrossBrand
open Objects
open Iteration.CrossBrand
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell root arrayProto valuesFn helperProto)
open IteratorPlan (hidden staticRead static_get iterProto)
open IteratorShape (functionProto ordinaryFunction)

def callId := IteratorInputs.start.nodes.length
def objectId := callId + 1
def getProtoId := callId + 2
def nextFn := callId + 3
def leaveFn := callId + 4
def throwFn := callId + 5
def genProto := callId + 6
def ownProto := callId + 7
def genFn := callId + 8

def prototype : Brand → ObjectId
  | .empty => genProto
  | .helper => helperProto

def method : Brand → Method → Option ObjectId
  | .empty,.next => some nextFn
  | .empty,.leave => some leaveFn
  | .empty,.raise => some throwFn
  | .helper,.next => some IteratorTrace.nextFn
  | .helper,.leave => some IteratorTrace.returnFn
  | .helper,.raise => none

def initial : Memory :=
  let fn := Object.mk (some root) true [(key "call",hidden callId)]
  let proto : Object := {prototype := some iterProto,properties :=
    [(key "next",hidden nextFn),(key "return",hidden leaveFn),(key "throw",hidden throwFn)]}
  let ctor : Object := {ordinaryFunction with properties := [(key "getPrototypeOf",hidden getProtoId)]}
  let own : Object := {prototype := some genProto}
  let generator : Object := {properties := [(key "prototype",.data (.object ownProto) true false false)]}
  let global := IteratorSurface.globalNode.put (key "Object") (hidden objectId)
  let h := IteratorInputs.start.setNode IteratorSurface.globalId global
  let h := h.setNode arrayProto (IteratorTrace.arrayObject.put (key "values") (hidden valuesFn))
  let h := (h.setNode functionProto fn).setNode IteratorTrace.nextFn ordinaryFunction
  let h := h.setNode IteratorTrace.returnFn ordinaryFunction
  {h with nodes := h.nodes ++ [ordinaryFunction,ctor,ordinaryFunction,ordinaryFunction,
    ordinaryFunction,ordinaryFunction,proto,own,generator]}

def Read (h : Memory) (id : ObjectId) (k : Key) (v : V) :=
  ∀ op : Calls Cell, Get op h id k (.object id) h.nodes.length (.normal v,h)

def protoBinding : Bool :=
  decide (staticRead initial IteratorSurface.globalId (key "Object") = some (.object objectId)) &&
  decide (staticRead initial objectId (key "getPrototypeOf") = some (.object getProtoId))

def Bound :=
    Read initial IteratorSurface.globalId (key "Object") (.object objectId) ∧
    Read initial objectId (key "getPrototypeOf") (.object getProtoId)

theorem get_prototype_binding (ok : protoBinding = true) : Bound := by
  obtain ⟨global,call⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨static_get (of_decide_eq_true global),static_get (of_decide_eq_true call)⟩

def parent (h : Memory) (id : ObjectId) : Option ObjectId := do
  let (.normal (.object p),_) ← Lineage.direct h id | none
  return p

theorem parent_read {h i p} (ok : parent h i = some p) (realm : Boxing.Realm Cell) :
    Lineage.objectGet realm h (.object i) = some (.normal (.object p),h) := by
  rw [Lineage.object_agrees]
  obtain ⟨⟨c,t⟩,direct,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,_,eq⟩ := Lineage.direct_iff.mp direct
  cases eq
  cases pr : o.prototype with
  | none => rw [pr] at rest; cases rest
  | some j =>
    rw [pr] at rest direct
    cases rest
    exact direct

def generate (h : Memory) : Option (ObjectId × Memory) := do
  guard (decide (staticRead h genFn (key "prototype") = some (.object ownProto)))
  return h.allocate {prototype := some ownProto}

def Generated (h : Memory) (i : ObjectId) (t : Memory) :=
  Read h genFn (key "prototype") (.object ownProto) ∧
  h.node i = none ∧ t.node i = some {prototype := some ownProto} ∧
  h.allocate {prototype := some ownProto} = (i,t)

theorem generated {h i t} (ok : generate h = some (i,t)) : Generated h i t := by
  obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨static_get (of_decide_eq_true (guarded read)),h.allocate_fresh {prototype := some ownProto},
    h.node_allocate {prototype := some ownProto},rfl⟩

end JsProof.Test262.IteratorCrossBrand
