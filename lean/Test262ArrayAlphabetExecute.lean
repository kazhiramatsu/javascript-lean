import Test262ArrayAlphabetRealm

/-!
The generic setup, scan, stable permutation and write steps also
certify the ordinary sort machine. Coercion witnesses refer to the
heap after the last indexed read and before the first indexed write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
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

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

open ArraySort (Executes prepare scan Visits Ordered sorted)

def Program.receiver (p : Program) := if p.sortLeft then leftId else rightId
def Program.argument (p : Program) : V := if p.descending then .object sorter else .undef
def Program.request (p : Program) : ArraySort.Request :=
  ⟨.sort,.object p.receiver,p.argument⟩

def Program.sorting (p : Program) : ArraySort.Ops State where
  range := ArrayBorrow.ops
  comparison _ fn := if fn = p.argument then some (some p.rank) else none

theorem prepare_key {p : Program} {h plan t}
    (ok : prepare p.sorting h p.request = some (.normal plan,t)) : plan.key = p.rank := by
  have selected : p.sorting.comparison h p.request.comparator = some (some p.rank) := by
    change (if p.argument = p.argument then some (some p.rank) else none) = _
    rw [ite_eq_left rfl]
  rw [prepare,selected] at ok
  dsimp only [Bind.bind,Option.bind] at ok
  obtain ⟨⟨step,_⟩,_,ok⟩ := unpack ok
  cases step <;> cases ok
  rfl

def Program.execute (p : Program) (h : Memory) : Option Memory := do
  guard (checkedField h p.receiver sortKey method)
  let (.normal plan,u) ← prepare p.sorting h p.request | none
  let (.normal xs,t) ← scan p.sorting plan u 0 [] 42 | none
  guard (methods t)
  let ys ← sorted p.rank xs
  let (.normal (),z) ← ArrayRange.perform p.sorting.range t (ArraySort.script plan ys) | none
  guard (decide (z.extra.bad = false))
  return z

def Program.Executed (p : Program) (h z : Memory) :=
  Reads h p.receiver sortKey method ∧ z.extra.bad = false ∧
    ∃ plan u t xs ys work,
      prepare p.sorting h p.request = some (.normal plan,u) ∧
      Visits p.sorting plan u 0 [] (.normal xs,t) work ∧ Certified p t xs ys ∧
      ArrayRange.Steps p.sorting.range t (ArraySort.script plan ys) (.normal (),z) ∧
      Executes p.sorting h p.request (.normal (.object plan.target),z) work

theorem executed {p : Program} {h z} (ok : p.execute h = some z) : p.Executed h z := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨setup,u⟩,start,ok⟩ := unpack ok
  cases setup with
  | normal plan =>
    obtain ⟨⟨seen,t⟩,scan,ok⟩ := unpack ok
    cases seen with
    | normal xs =>
      obtain ⟨_,valid,ok⟩ := unpack ok
      obtain ⟨ys,order,ok⟩ := unpack ok
      obtain ⟨⟨status,_⟩,writes,ok⟩ := unpack ok
      cases status with
      | normal _ =>
        obtain ⟨_,good,ok⟩ := unpack ok
        cases ok
        obtain ⟨cost,visits,_⟩ := ArraySort.scan_iff.mp scan
        have stable := ArraySort.sorted_iff.mp order
        have permutation := certified (guarded valid) stable
        have edits := ArrayRange.perform_iff.mp writes
        rw [← prepare_key start] at stable
        have whole := ArraySort.Executes.ordered start visits stable edits
        exact ⟨checked_get (guarded method),of_decide_eq_true (guarded good),
          plan,u,t,xs,ys,cost,start,visits,permutation,edits,whole⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayAlphabet
