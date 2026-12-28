import Test262ArrayEdgeWrites
import ObjectArrayPushPrefix

/-!
Run an edit on the ordinary object. The scheduling budget covers
concrete placements, moves or deletes. It never bounds the receiver
length or supplies a normal outcome for a truncated execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

def Edit.run (e : Edit) : Option Memory := do
  let h ← e.setup
  guard (e.begin h)
  let out ← e.execute h
  guard (e.accepts out)
  return out.2

def Edit.Edited (e : Edit) (h : Memory) (out : Reply) :=
  ∃ work, work ≤ 16 ∧
    match e.range with
    | some m => ArrayRange.Executes rangeOps h ⟨m,.object source,e.args⟩ out work
    | none => ArrayUpdate.Executes editOps h (push source e.args) out work

def Edit.Complete (e : Edit) (t : Memory) :=
  ∃ h out, e.setup = some h ∧ e.begin h = true ∧ e.Edited h out ∧
    e.accepts out = true ∧ out.2 = t

variable {e : Edit} {h t : Memory} {out : Reply}

theorem executed_iff : e.execute h = some out ↔ e.Edited h out := by
  rw [Edit.execute,Edit.Edited]
  cases e.range with
  | some m =>
    rw [ArrayRange.invoke_iff]
    exact ⟨fun ⟨_,run,bound⟩ => ⟨_,bound,run⟩,fun ⟨_,bound,run⟩ => ⟨_,run,bound⟩⟩
  | none =>
    rw [ArrayUpdate.invoke_iff]
    exact ⟨fun ⟨_,run,bound⟩ => ⟨_,bound,run⟩,fun ⟨_,bound,run⟩ => ⟨_,run,bound⟩⟩

theorem edit_iff : e.run = some t ↔ e.Complete t := by
  constructor
  · intro ok
    obtain ⟨_,init,rest⟩ := unpack ok
    obtain ⟨_,hit,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    exact ⟨_,_,init,guarded hit,executed_iff.mp ran,guarded seen,rfl⟩
  · rintro ⟨_,_,init,hit,exec,seen,rfl⟩
    rw [Edit.run,init]
    dsimp only [Bind.bind,Option.bind]
    rw [hit,executed_iff.mpr exec]
    dsimp only [Bind.bind,Option.bind]
    rw [seen];rfl

theorem push_commits (run : e.Complete t) (kind : e.range = none) :
    ∃ h before action after prior,
      e.setup = some h ∧
      ArrayEdit.placements source e.size e.args ++ [.resize source (e.size+e.args.length)] =
        before ++ action :: after ∧
      ArrayEdit.Steps editOps h before ⟨.normal (),prior,before⟩ ∧
      ArrayEdit.Action.perform editOps prior action = some (.typeError,t) := by
  obtain ⟨h,⟨status,u⟩,start,valid,⟨work,_,exec⟩,ok,rfl⟩ := run
  rw [Edit.begin,kind] at valid
  rw [Edit.accepts,kind] at ok
  rw [kind] at exec
  have fail : status = .typeError :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  subst status
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨len,small⟩ := Bool.and_eq_true_iff.mp left
  have fit := of_decide_eq_true (Bool.and_eq_true_iff.mp right).2
  have size : editOps.base.get h source lengthKey = some (.normal (num e.size),h) :=
    get_iff.mp (checked_get len)
  have measured : ArrayEdit.measure editOps h source =
      some (.normal (ArraySearch.truncate (.ofNat e.size)),h) := by
    rw [ArrayEdit.measured size]
    rfl
  obtain ⟨_,_,_,_,ordered,earlier,last⟩ := ArrayUpdate.push_prefix measured
    (ArraySearch.length_nat (of_decide_eq_true small)) fit exec
  exact ⟨_,_,_,_,_,start,ordered,earlier,last⟩
end JsProof.Test262.ArrayEdge
