import Test262FunctionComputedNameBuild

/-! The default constructor reads the actual prototype and installs enumerable own field values on a fresh instance. Each arrow runs NamedEvaluation with its computed key as the hint. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (State projected)
open FunctionSurface (read call)

structure Instance where
  ctor : ObjectId
  proto : ObjectId
  self : ObjectId
  state : State

def allocate (c : Class) := c.state.allocate {prototype:=some c.proto}

def construct (c : Class) (es : List Entry) : Option Instance := do
  guard (read (projected c.state) c.ctor (key "prototype") == some (.object c.proto))
  let (i,t) := allocate c
  let u ← install ⟨i,none⟩ (fields es) t
  return ⟨c.ctor,c.proto,i,u⟩

def Constructed (c : Class) (es : List Entry) (r : Instance) :=
  Get call (projected c.state) c.ctor (key "prototype") (.object c.ctor) 4
    (.normal (.object c.proto),projected c.state) ∧
  r.ctor = c.ctor ∧ r.proto = c.proto ∧ r.self = (allocate c).1 ∧
  c.state.h.node r.self = none ∧
  (allocate c).2.h.node r.self = some {prototype:=some c.proto} ∧
  Entries ⟨r.self,none⟩ (fields es) (allocate c).2 r.state

theorem constructed {c es r} (ok : construct c es = some r) : Constructed c es r := by
  obtain ⟨_,proto,k⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,installedAll,k⟩ := Assign.bind_some_iff.mp k
  cases k
  exact ⟨FunctionSurface.read_get (eq_of_beq (guarded proto)),rfl,rfl,rfl,
    c.state.h.allocate_fresh {prototype:=some c.proto},
    c.state.h.node_allocate {prototype:=some c.proto},installed installedAll⟩

end JsProof.Test262.FunctionComputedName
