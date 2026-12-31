import Test262TemporalRelativeShapeEntry

/-!
Follow the receiver check or copy both operands in order. Get largestUnit before relativeTo only for round. A failure at relativeTo precedes unit and roundingIncrement. The caller supplies the proof of the precise conversion fault.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeShape
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Atom Bag Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Home Operands Constructed Second)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

open TemporalRelativeReject (Earlier ReadMethod Entered trace)
open TemporalPrecision (Seen)

structure Access (w : World S) (id : ObjectId) (a : Action) (x : V) : Prop where
  previous : Earlier w id a x
  relative : Seen w id (a.options x) .relativeTo
  value : (a.options x).lookup .relativeTo = x
  stops : Options.Field.unit ∉ trace a.method ∧ Options.Field.roundingIncrement ∉ trace a.method

theorem access (h : Home r fn a w) (ok : a.checked = true)
    (node : w.heap.node k = some ((a.options x).object r fn)) : Access w k a x := by
  have seen := TemporalPrecision.visible h.clean node
  refine ⟨?_,seen _,rfl,?_⟩
  · intro round
    have unit := (Bool.and_eq_true_iff.mp ok).2
    rw [round] at unit
    exact ⟨seen _,by rw [Action.options,round];rfl,of_decide_eq_true unit⟩
  · cases a.method <;> decide

abbrev Conversion (S : Type) := World S → V → Fault → Prop

structure Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (a : Action)
    (i j : ObjectId) (why : Conversion S) (fault : Fault) (x : V) (w z : World S) : Prop where
  listed : a.method.site.target.Listed
  saved : Operands r w i j
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn a.method.site.target
  callable : r.calls r.fn = true
  lookup : ReadMethod r a.method i w
  attempt : ∃ t id v,
    id = w.heap.nodes.length ∧ t = w.push ((a.options x).object r fn) none ∧
    Entered r a.method i j id t v ∧ Access v id a x ∧ why v x fault ∧ TemporalTypes.Caught r e v z fault

theorem call {why : Conversion S} (strict : Bool) (h : Installed r e fn a w)
    (pair : Operands r w i j) (ok : a.checked = true) (fault : Fault)
    (bad : ∀ v, w.extendsHeap v → why v x fault) :
    ∃ z, Call strict r e fn a i j why fault x w z ∧ w.extendsHeap z := by
  have live := h.home.live
  have member : ReadMethod r a.method i w := by
    intro proto
    have eq : a.method.site.family = .duration := by cases a.method <;> rfl
    exact TemporalInvalid.Ready.method (eq.symm ▸ pair.first.ready) live proto
  obtain ⟨_,node,_,wt⟩ := World.push_state w ((a.options x).object r fn) none
  obtain ⟨v,entered,tv⟩ := TemporalRelativeReject.entered a.method w.heap.nodes.length (pair.more wt)
  have wv := World.append wt tv
  have links := access (h.home.keep wv) ok (tv.2 _ _ node).1
  obtain ⟨z,caught,vz⟩ := TemporalTypes.caught (h.errors.preserved wv) fault
  exact ⟨z,⟨TemporalBuiltin.listed (Bool.and_eq_true_iff.mp ok).1,pair,live.resolved strict,
    live.callable,member,_,_,v,rfl,rfl,entered,links,bad _ wv,caught⟩,World.append wv vz⟩

end JsProof.Test262.TemporalRelativeShape
