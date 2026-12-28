import Test262ArraySortHooksBody

/-!
Only writes below the actual current length are admitted. The array
exotic data write and ordinary setter dispatch agree there. A deletion
acts on the receiver's own property and never invokes its prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

def Program.put (p : Program) (h : Memory) (id : ObjectId) (k : Key) (v : V) :
    Option (Outcome State Unit) := do
  guard (decide (id = source))
  let o ← h.node id
  let (n,_) ← Arrays.lengthOf o
  let j ← k.arrayIndex
  guard (decide (j < n))
  (Objects.set p.calls h id k v (.object id) h.nodes.length).map ArrayBorrow.requireOK

def Program.ops (p : Program) : ArraySort.Ops State :=
  let a := ArrayCopy.range .plain p.calls
  ArrayCopy.sorting {a with edit := {a.edit with put:=p.put,erase:=ArrayBorrow.erase}}

variable {p : Program} {h t : Memory} {k : Key} {v : V} {out : Outcome State Unit}

theorem written (ok : p.put h source k v = some out) :
    ∃ o n w j raw, h.node source = some o ∧ Arrays.lengthOf o = some (n,w) ∧
      k.arrayIndex = some j ∧ j < n ∧
      Set p.calls h source k v (.object source) h.nodes.length raw ∧
      Arrays.Inside.perform p.calls h source o n w k v h.nodes.length = some raw ∧
      ArrayBorrow.requireOK raw = out := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨⟨n,w⟩,size,ok⟩ := unpack ok
  obtain ⟨j,idx,ok⟩ := unpack ok
  obtain ⟨_,less,ok⟩ := unpack ok
  obtain ⟨raw,set,reply⟩ := Assign.map_some ok
  have lt : j < n := of_decide_eq_true (guarded less)
  refine ⟨o,n,w,j,raw,node,size,idx,lt,set_iff.mpr set,?_,reply⟩
  rw [← Arrays.Inside.ordinary node idx lt]
  exact set

def inherited (h : Memory) (k : Key) :=
  search h source k h.nodes.length =
    some (some ⟨root,.accessor (some getter) (some setter) false false⟩)

theorem getter_body (hit : inherited h k)
    (seen : p.ops.range.edit.base.get h source k = some (.normal v,t)) :
    Get p.calls h source k (.object source) h.nodes.length (.normal v,t) ∧
    v = .primitive p.read ∧ Logged h p.logged t := by
  change Objects.get p.calls h source k (.object source) h.nodes.length = _ at seen
  refine ⟨get_iff.mpr seen,?_⟩
  rw [Objects.get,hit] at seen
  have run : p.calls getter (.object source) [] h = (.normal v,t) := Option.some.inj seen
  cases called run with
  | get log => exact ⟨rfl,log⟩

theorem setter_body (hit : inherited h k) (ok : p.put h source k v = some (.normal (),t)) :
    Set p.calls h source k v (.object source) h.nodes.length (.normal true,t) ∧
    ∃ s, ObjectBox.text v = some s ∧ Logged h (p.introText ++ s) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,actual,inside,finish⟩ := written ok
  rw [Arrays.Inside.setter v p.calls hit] at inside
  cases run : p.calls setter (.object source) [v] h with
  | mk r u =>
    rw [run] at inside
    cases inside
    cases r with
    | normal =>
      cases finish
      cases called run with
      | set convert logged => exact ⟨actual,_,convert,logged⟩
    | _ => cases finish

theorem erased (ok : p.ops.range.edit.erase h source k = some (.normal (),t)) :
    Deletion.Removed h source k (.normal true,t) := by
  obtain ⟨⟨r,_⟩,deleted,eq⟩ := ArrayBorrow.deleted ok
  cases r with
  | normal b => cases b <;> cases eq; exact deleted
  | _ => cases eq
end JsProof.Test262.ArraySortHooks
