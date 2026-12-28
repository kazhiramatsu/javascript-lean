import Test262ArrayBorrowEdit

/-!
The array literal is the lookup base, not the receiver passed to sort.
Check the returned object's primitive slot, allocation and prototype path.
Null and undefined error at ToObject before sorting starts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

def lookup (h : Memory) := h.allocate (literal [])

def Order.receiver (c : Order) (h : Memory) : V :=
  match c.value with
  | some d => .primitive d
  | none => .symbol (h.nodes.length+1024)

def Order.request (c : Order) (h : Memory) : ArraySort.Request :=
  ⟨.sort,c.receiver h,.undef⟩

def sortOps := ArrayCopy.sorting ops

def checkSort (h : Memory) (c : Order) : Reply → Bool
  | (.typeError,t) => c.want.isNone && !t.extra.bad
  | (.normal (.object j),t) =>
    match c.want with
    | some k => !t.extra.bad &&
        decide (h.node j = none ∧ t.extra.wrapped = some (j,c.receiver h)) &&
        decide (Lineage.contains t j k.id = some true)
    | none => false
  | _ => false

def sort (h : Memory) (c : Order) : Option Memory := do
  let (i,g) := lookup h
  guard (checkedField g i (key "sort") (.object methodId) &&
    checkedField g methodId (key "call") (.object callId))
  let r ← ArraySort.invoke sortOps g (c.request g) 16
  guard (checkSort g c r)
  return r.2

def Matched (h : Memory) (c : Order) : Reply → Prop
  | (.typeError,t) => c.want = none ∧ t.extra.bad = false
  | (.normal (.object j),t) =>
      ∃ k, c.want = some k ∧ t.extra.bad = false ∧
        h.node j = none ∧ t.extra.wrapped = some (j,c.receiver h) ∧ Reach t j k.id
  | _ => False

def Sorted (h : Memory) (c : Order) (t : Memory) : Prop :=
  let (i,g) := lookup h
  Get IteratorCells.invoke g i (key "sort") (.object i) g.nodes.length
    (.normal (.object methodId),g) ∧
  Get IteratorCells.invoke g methodId (key "call") (.object methodId) g.nodes.length
    (.normal (.object callId),g) ∧
  ∃ status n, ArraySort.Executes sortOps g (c.request g) (status,t) n ∧ Matched g c (status,t)

theorem matched {h c r} (ok : checkSort h c r = true) : Matched h c r := by
  obtain ⟨status,t⟩ := r
  cases status with
  | typeError =>
    obtain ⟨test,valid⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨?_,by simpa only [Bool.not_eq_true'] using valid⟩
    cases eq : c.want with
    | none => rfl
    | some => rw [eq] at test;cases test
  | throwValue => cases ok
  | normal v =>
    cases v with
    | object j =>
      rw [checkSort] at ok
      cases want : c.want with
      | none => rw [want] at ok;cases ok
      | some k =>
        rw [want] at ok
        obtain ⟨checks,path⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨valid,boxed⟩ := Bool.and_eq_true_iff.mp checks
        obtain ⟨fresh,stored⟩ := of_decide_eq_true boxed
        exact ⟨k,want,by simpa only [Bool.not_eq_true'] using valid,fresh,stored,
          (Lineage.contains_iff (of_decide_eq_true path)).mp rfl⟩
    | _ => cases ok

theorem sorted {h c t} (ok : sort h c = some t) : Sorted h c t := by
  obtain ⟨_,available,next⟩ := unpack ok
  obtain ⟨method,call⟩ := Bool.and_eq_true_iff.mp (guarded available)
  obtain ⟨⟨_,_⟩,ran,rest⟩ := unpack next
  obtain ⟨_,checks,eq⟩ := unpack rest
  cases eq
  obtain ⟨n,executes,_⟩ := ArraySort.invoke_iff.mp ran
  exact ⟨checked_get method,checked_get call,_,n,executes,matched (guarded checks)⟩
end JsProof.Test262.ArrayBorrow
