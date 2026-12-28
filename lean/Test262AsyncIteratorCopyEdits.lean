import Test262AsyncIteratorCopySetup
import ObjectArrayWrite
import ObjectDelete

/-!
The caller mutates only its fresh source array. No index or length
setter can occur. Pop deletes the only index at or above the new
length before setting that length. Here push and pop discard their
return values. The iterator cursor and all other objects survive.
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

def write (o : Object) (n k x : Nat) : Option Object := do
  guard (k < Arrays.maxLength)
  let (true,t) := Arrays.writeElement o n true (indexKey k) (ArrayFrom.index x) | none
  return t

def Edit.perform (e : Edit) (h : Memory) (o : Object) (n : Nat) : Option Object := do
  match e with
  | .put k x => write o n k x
  | .push x =>
    let out ← write o n n x
    guard (Arrays.lengthOf out = some (n+1,true))
    return Arrays.withLength out (n+1) true
  | .pop =>
    if n = 0 then return Arrays.withLength o 0 true
    let _ ← Indexed.read h source (indexKey (n-1))
    let (.normal true,t) ← Deletion.remove h source (indexKey (n-1)) | none
    return Arrays.withLength (← t.node source) (n-1) true

def Edit.run (e : Edit) (h : Memory) : Option Memory := do
  let o ← h.node source
  guard (o.prototype = some arrayProto)
  let (n,true) ← Arrays.lengthOf o | none
  let t ← e.perform h o n
  return h.setNode source t

def edit (h : Memory) : List Edit → Option Memory
  | [] => some h
  | e::es => do edit (← e.run h) es

variable {h t : Memory} {o z : Object} {k n x : Nat}

theorem write_key (ok : write o n k x = some z) :
    ∃ d, o.replacement (indexKey k) (ArrayFrom.index x) = some d ∧
      z.own (indexKey k) = some d := by
  obtain ⟨_,bound,ok⟩ := unpack ok
  cases made : Arrays.writeElement o n true (indexKey k) (ArrayFrom.index x) with
  | mk changed a =>
    rw [made] at ok
    cases changed with
    | false => cases ok
    | true =>
      cases ok
      obtain ⟨d,replaced,inside|past⟩ := Arrays.write_changed made
      · rw [inside.2]; exact ⟨_,replaced,Object.own_put ..⟩
      · obtain ⟨i,isIndex,_,_,eq⟩ := past
        rw [eq,Arrays.length_frame _ _ _ (Arrays.index_ne_length isIndex)]
        exact ⟨_,replaced,Object.own_put ..⟩

theorem popped (pos : n ≠ 0) (ok : Edit.pop.perform h o n = some z) :
    ∃ v t own, Indexed.read h source (indexKey (n-1)) = some v ∧
      Deletion.Removed h source (indexKey (n-1)) (.normal true,t) ∧
      t.node source = some own ∧ z = Arrays.withLength own (n-1) true := by
  rw [Edit.perform,ite_eq_right pos] at ok
  obtain ⟨v,read,ok⟩ := unpack ok
  obtain ⟨⟨out,u⟩,removed,ok⟩ := unpack ok
  cases out with
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      obtain ⟨a,node,ok⟩ := unpack ok
      cases ok;exact ⟨_,_,_,read,Deletion.remove_iff.mp removed,node,rfl⟩
  | _ => cases ok

theorem changed {e : Edit} (ok : e.run h = some t) :
    ∃ obj, t = h.setNode source obj ∧ t.node source = some obj := by
  obtain ⟨o,found,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨n,w⟩,_,ok⟩ := unpack ok
  cases w with
  | false => cases ok
  | true =>
    obtain ⟨_,_,ok⟩ := unpack ok
    cases ok;exact ⟨_,rfl,Heap.node_setNode found _⟩

theorem preserves {es : List Edit} (ok : edit h es = some t) :
    t.extra = h.extra ∧ ∀ i, i ≠ source → t.node i = h.node i := by
  induction es generalizing h with
  | nil => cases ok;exact ⟨rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨u,step,more⟩ := unpack ok
    obtain ⟨_,rfl,_⟩ := changed step
    obtain ⟨slots,frame⟩ := ih more
    exact ⟨slots,fun i ne => (frame i ne).trans (Heap.node_setNode_other _ ne _)⟩
end JsProof.Test262.AsyncIteratorCopy
