import Test262AsyncIteratorCloseRead

/-!
Construct the iterator and acquire its next method before invoking the
constructor. The custom receiver is the original iterator for all three
method calls. Non-configurable index 0 can still be writable. The
conflict comes from CreateDataProperty demanding configurability.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Tokens Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

set_option exponentiation.threshold 4096

def identity := IteratorCells.Id.mapFn
def returning := IteratorCells.Id.throwFn
def nextMethod := IteratorCells.Id.next

def symbol (asyncBody : Bool) : Key :=
  if asyncBody then AsyncIteratorCopy.asyncKey else iteratorKey

def realm (asyncBody : Bool) : Memory :=
  let o := plain.put nextKey (.fresh (.object nextMethod))
  let o := o.put returnKey (.fresh (.object returning))
  let o := o.put (symbol asyncBody) (.fresh (.object identity))
  AsyncIteratorReject.realm o

def method (h : Memory) : Option Bool := do
  match ← AsyncIteratorReject.method h .asyncIterator with
  | .absent =>
    let .found fn ← AsyncIteratorReject.method h .iterator | none
    guard (fn = identity)
    return false
  | .found fn =>
    guard (fn = identity)
    return true
  | _ => none

theorem selected (b : Bool) : method (realm b) = some b := by cases b <;> rfl

def self (receiver : V) (args : List V) : Option V := do
  guard (args = [])
  return receiver

def prepare (b : Bool) : Option (Memory × Nat × Nat) := do
  let h := realm b
  let selected ← method h
  guard (selected = b)
  let .object it ← self (.object source) [] | none
  let .object fn ← Indexed.read h it nextKey | none
  guard (fn = nextMethod)
  return (h,it,fn)

theorem prepared (b : Bool) :
    prepare b = some (realm b,source,nextMethod) ∧
    Indexed.read (realm b) source returnKey = some (.object returning) := by
  cases b <;> exact ⟨rfl,rfl⟩

def fixed : Descriptor := .data (ArrayFrom.index 0) true true false

def ordinary : Object := {prototype:=some IteratorCells.Id.control}

def freshReceiver (h : Memory) : Option (Nat × Memory) := do
  let (i,t) := h.allocate ordinary
  let o ← Objects.Properties.define ordinary (indexKey 0) (.full fixed)
  return (i,t.setNode i o)

theorem refused {h i t} (ok : freshReceiver h = some (i,t)) (v : V) :
    h.node i = none ∧
    (∃ o, t.node i = some o ∧ o.own (indexKey 0) = some fixed ∧
      ¬ ∃ after, Objects.Properties.Applied o (indexKey 0) (.full (.fresh v)) after) ∧
    ArrayFrom.ordinaryDefine t i 0 v = some (.typeError,t) := by
  let o := ordinary.put (indexKey 0) fixed
  have eq : freshReceiver h =
      some (h.nodes.length,(h.allocate ordinary).2.setNode h.nodes.length o) := rfl
  cases Option.some.inj (ok.symm.trans eq)
  have node := Heap.node_setNode (h.node_allocate ordinary) o
  have denied : ¬ ∃ after,
      Objects.Properties.Applied o (indexKey 0) (.full (.fresh v)) after :=
    Objects.Properties.rejected_iff.mp rfl
  exact ⟨h.allocate_fresh ordinary,⟨o,node,rfl,denied⟩,ArrayFrom.unavailable node denied⟩

structure Active where
  attempt : Attempt
  heap : Memory
  iterator : ObjectId
  fn : ObjectId
  target : ObjectId
  promises : List (Nat × Nat) := []

def target (h : Memory) : Cause → Option (Nat × Memory)
  | .mapper .. => do
    let (.normal i,t) ← IteratorCells.arrayTarget h none | none
    return (i,t)
  | .locked => freshReceiver h

def setup (a : Attempt) : Option Active := do
  match a.source with
  | .custom ch =>
    let (h,it,fn) ← prepare ch.asyncSource
    let (i,t) ← target h a.cause
    return ⟨a,t,it,fn,i,[]⟩
  | .literal xs pre =>
    let .mapper .. := a.cause | none
    let s ← (AsyncIteratorCopy.Input.array xs pre).start
    let .sync it fn := s.route | none
    return ⟨a,s.heap,it,fn,s.target,s.promises⟩

theorem before_construct {ch cause s} (ok : setup ⟨.custom ch,cause⟩ = some s) :
    s.iterator = source ∧ s.fn = nextMethod ∧
    target (realm ch.asyncSource) cause = some (s.target,s.heap) ∧
    s.attempt = ⟨.custom ch,cause⟩ := by
  obtain ⟨⟨h,it,fn⟩,got,rest⟩ := unpack ok
  cases Option.some.inj (got.symm.trans (prepared _).1)
  obtain ⟨⟨_,_⟩,made,rest⟩ := unpack rest
  cases rest
  exact ⟨rfl,rfl,made,rfl⟩
end JsProof.Test262.AsyncIteratorClose
