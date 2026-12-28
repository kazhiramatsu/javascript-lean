import Test262ArrayIncludesRead
import ObjectArraySearchPrelude

/-!
The access method is inherited by each new array and Function.prototype.call
is resolved separately. A comparison can pass only after a captured length
and the complete search trace, including Get on every visited index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

abbrev Lookup := ArraySearch.Lookup State

def fn : Object := {prototype := some functionProto}

def prototype :=
  let a := IteratorCells.arrayPrototype.put (key "includes") (.data (.object methodId) true false true)
  a.put (key "push") (.data (.object pushId) true false true)

def base (env : Object) :=
  let h := ArrayPrepare.installed .forEach plain plain env
  ((h.setNode arrayProto prototype).allocate fn).2

def receiver (h : Memory) : Option Memory := do
  let (i,t) := h.allocate (literal [])
  guard (checkedField t i (key "includes") (.object methodId))
  guard (checkedField t methodId (key "call") (.object callId))
  return t

def ops (get : Lookup) : ArraySearch.Ops State :=
  {(IteratorCells.callback .undef).base with get:=get, has:=fun _ _ _ => none}

def request (i : ObjectId) (c : Check) : Request :=
  ⟨.includes,.object i,.primitive c.needle,none⟩

def call (get : Lookup) (h : Memory) (i : ObjectId) (c : Check) : Option Memory := do
  let t ← receiver h
  let (.normal value,u) ← ArraySearch.invoke (ops get) t (request i c) 16 | none
  guard (decide (value = flag c.want))
  return u

def Called (get : Lookup) (h : Memory) (i : ObjectId) (c : Check) (t : Memory) :=
  ∃ u tr, receiver h = some u ∧ ArraySearch.Searches (ops get) u (request i c) tr ∧
    tr.keys.length ≤ 16 ∧ (tr.result.map (ArraySearch.answer .includes),tr.heap) =
      (.normal (flag c.want),t)

variable {get : Lookup} {h t : Memory} {i : ObjectId} {c : Check}

theorem resolved (ok : receiver h = some t) :
    ∃ j, h.node j = none ∧ h.allocate (literal []) = (j,t) ∧
      t.node j = some (literal []) ∧
      Get IteratorCells.invoke t j (key "includes") (.object j) t.nodes.length (.normal (.object methodId),t) ∧
      Get IteratorCells.invoke t methodId (key "call") (.object methodId) t.nodes.length
        (.normal (.object callId),t) := by
  obtain ⟨_,method,rest⟩ := unpack ok
  obtain ⟨_,caller,last⟩ := unpack rest
  cases last
  exact ⟨_,h.allocate_fresh _,rfl,Heap.node_allocate ..,checked_get (guarded method),checked_get (guarded caller)⟩

theorem call_iff : call get h i c = some t ↔ Called get h i c t := by
  constructor
  · intro ok
    obtain ⟨_,rcv,rest⟩ := unpack ok
    obtain ⟨⟨status,_⟩,ran,last⟩ := unpack rest
    cases status with
    | normal =>
      obtain ⟨_,yes,done⟩ := unpack last
      cases done
      obtain ⟨_,steps,n,eq⟩ := ArraySearch.invoke_iff.mp ran
      cases of_decide_eq_true (guarded yes)
      exact ⟨_,_,rcv,steps,n,eq⟩
    | _ => cases last
  · rintro ⟨u,tr,ok,steps,n,eq⟩
    have ran := (ArraySearch.invoke_iff (result := (.normal (flag c.want),t))).mpr ⟨tr,steps,n,eq⟩
    refine repack ok (repack ran ?_)
    exact repack (GeneratorMeta.entrust (decide_eq_true rfl)) rfl

theorem Called.trace (ok : Called get h i c t) :
    ∃ u raw v n a tr, receiver h = some u ∧ get u i lengthKey = some (.normal raw,v) ∧
      (ops get).convert v raw = some (.normal n,a) ∧
      ArraySearch.Reads get i (.primitive c.needle)
        (ArraySearch.window .includes (ArraySearch.toLength n) none) a 0 tr ∧
      (tr.result.map (ArraySearch.answer .includes),tr.heap) = (.normal (flag c.want),t) := by
  obtain ⟨u,tr,rcv,steps,_,eq⟩ := ok
  cases steps with
  | typeError | thrown => cases eq
  | ready prep visits =>
    obtain ⟨_,_,_,_,_,_,box,raw,conv,start⟩ := ArraySearch.measured_iff.mp prep
    cases box
    refine ⟨_,_,_,_,_,tr,rcv,raw,conv,?_,eq⟩
    generalize ArraySearch.toLength _ = n at *
    cases start with
    | empty | omitted => exact visits.reads rfl
    | converted arg => cases arg
end JsProof.Test262.ArrayIncludes
