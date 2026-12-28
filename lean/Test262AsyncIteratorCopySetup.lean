import Test262AsyncIteratorCopyRealm

/-!
GetMethod uses the original argument as receiver. A missing
async method permits the sync lookup. Only an absent sync method
selects LengthOfArrayLike. Pin the iterator's next method before
allocating the result array and preserve its identity across awaits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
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
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)

def getV (h : Memory) (v : V) (key : Key) : Option (V × Memory) := do
  let (i,t) ← receiver h v
  let x ← Indexed.read t i key
  return (x,t)

theorem getV_read {h v k x t} (ok : getV h v k = some (x,t)) :
    ∃ i, receiver h v = some (i,t) ∧
      ∀ call, Get call t i k v t.nodes.length (.normal x,t) := by
  obtain ⟨⟨i,u⟩,box,ok⟩ := unpack ok
  obtain ⟨_,read,ok⟩ := unpack ok
  cases ok
  refine ⟨i,box,?_⟩
  intro call
  obtain ⟨hit,path,eq⟩ := unpack read
  cases hit with
  | none => cases eq;exact ⟨_,search_iff.mpr path,.absent⟩
  | some entry =>
    obtain ⟨_,d⟩ := entry
    cases d with
    | data => cases eq;exact ⟨_,search_iff.mpr path,.data⟩
    | accessor => cases eq

inductive Route where
  | sync (iterator method : Nat)
  | indexed (receiver length : Nat)

def Route.size : Route → Option Nat
  | .sync .. => none
  | .indexed _ n => some n

structure Ready extends InputState where
  route : Route
  target : ObjectId

def acquire (v : V) (h : Memory) (fn : ObjectId) : Option (Nat × Memory) :=
  if fn = identityMethod then do
    let some (i,_) := h.extra.active | none
    guard (v = .object i)
    return (i,h)
  else do
    guard (fn = arrayIter ∨ fn = stringIter)
    let (.normal (.object i),t) := IteratorCells.invoke fn v [] h | none
    return (i,t)

def route (v : V) (h : Memory) : Option (Route × Memory) := do
  let (Value.primitive .undef,t) ← getV h v asyncKey | none
  let (method,u) ← getV t v iteratorKey
  match method with
  | .object fn =>
    let (i,w) ← acquire v u fn
    let .object next ← Indexed.read w i nextKey | none
    guard (decide (next = IteratorCells.Id.next))
    return (.sync i next,w)
  | .primitive .undef =>
    let (i,w) ← receiver u v
    let (.normal n,z) ← ArrayFrom.lengthOf (IteratorCells.hooks IteratorCells.invoke) w i | none
    return (.indexed i n,z)
  | _ => none

def Input.start (a : Input) : Option Ready := do
  let (v,s) ← a.evaluate
  let (r,t) ← route v s.heap
  let (.normal i,u) ← IteratorCells.arrayTarget t r.size | none
  return ⟨{s with heap:=u},r,i⟩

theorem initialized {a : Input} {s : Ready} (ok : a.start = some s) :
    ∃ v h t, a.evaluate = some (v,h) ∧ route v h.heap = some (s.route,t) ∧
      s.promises = h.promises ∧ t.node s.target = none ∧
      ∃ arr, Arrays.Constructs (some arrayProto) (ArrayFrom.args s.route.size) (some arr) ∧
        s.heap.node s.target = some arr := by
  obtain ⟨⟨v,h⟩,ev,ok⟩ := unpack ok
  obtain ⟨⟨r,t⟩,path,ok⟩ := unpack ok
  obtain ⟨⟨out,u⟩,created,ok⟩ := unpack ok
  cases out with
  | normal i =>
    cases ok
    obtain ⟨built,fresh,found,_⟩ := IteratorCells.array_created created
    exact ⟨_,_,_,ev,path,rfl,fresh,_,built,found⟩
  | _ => cases ok

theorem saved_method {v h i fn w} (ok : route v h = some (.sync i fn,w)) :
    ∃ t u method, getV h v asyncKey = some (.undef,t) ∧
      getV t v iteratorKey = some (.object method,u) ∧ acquire v u method = some (i,w) ∧
      fn = IteratorCells.Id.next ∧ Indexed.read w i nextKey = some (.object fn) := by
  obtain ⟨⟨x,t⟩,async,rest⟩ := unpack ok
  cases x with
  | primitive x =>
    cases x with
    | undef =>
      obtain ⟨⟨y,u⟩,sync,next⟩ := unpack rest
      cases y with
      | object method =>
        obtain ⟨⟨j,z⟩,acq,next⟩ := unpack next
        obtain ⟨m,read,next⟩ := unpack next
        cases m with
        | object actual =>
          obtain ⟨_,eq,done⟩ := unpack next
          cases done
          exact ⟨_,_,_,async,sync,acq,of_decide_eq_true (guarded eq),read⟩
        | _ => cases next
      | primitive y =>
        cases y with
        | undef =>
          obtain ⟨⟨_,_⟩,_,next⟩ := unpack next
          obtain ⟨⟨o,_⟩,_,next⟩ := unpack next
          cases o <;> cases next
        | _ => cases next
      | _ => cases next
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.AsyncIteratorCopy
