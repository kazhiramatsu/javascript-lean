import Test262ArrayEdgeRange
import ObjectArrayFoldExit

/-!
For reduceRight the last callback argument is ignored by the source
but preserved by the model. Each call creates a fresh pair and pushes
it to the same accumulator before checking the throw condition.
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

def pair (x index : Datum) := literal [some x,some index]

def record (h : Memory) (x index : Datum) : Option Memory := do
  guard (checkedField h control (key "push") (.object pushId))
  let (j,t) := h.allocate (pair x index)
  let (.normal _,u) ← ArrayUpdate.invoke IteratorMutate.edit t (push control [.object j]) 2 | none
  return u

def invoke (stop : Datum) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let [.object i,.primitive x,.primitive idx,.object r] := fn.args | none
  guard (decide (i = control ∧ r = source))
  let t ← record h x idx
  if GeneratorMeta.strict (.primitive x) (.primitive stop) then return (.throwValue (.object i),t)
  return (.normal (.object i),t)

def ops (f : Fold) : ArrayCallback.Ops State :=
  {IteratorCells.callback .undef with invoke := invoke f.stopping}

def request : ArrayCallback.Request :=
  ⟨.reduceRight,.object source,.object mapFn,some (.object control)⟩

def Fold.setup (f : Fold) := ArrayEdge.writes (startState f.size []) f.writes

def Fold.begin (f : Fold) (h : Memory) :=
  resolved h "reduceRight" methodId && decide (f.size ≤ limit) &&
    checkedField h source lengthKey (num f.size)

def loop (f : Fold) : ArrayCallback.Loop State := ⟨ops f,request,source,f.size,none⟩

variable {h t : Memory} {x index stop : Datum} {f : Fold} {fn : Invocation}

theorem recorded (ok : record h x index = some t) :
    Get IteratorCells.invoke h control (key "push") (.object control) h.nodes.length
      (.normal (.object pushId),h) ∧
    ∃ j first result, h.node j = none ∧ h.allocate (pair x index) = (j,first) ∧
      first.node j = some (pair x index) ∧
      ∃ n, ArrayUpdate.Executes IteratorMutate.edit first (push control [.object j])
        (.normal result,t) n ∧ n ≤ 2 := by
  obtain ⟨_,hit,rest⟩ := unpack ok
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack rest
  cases status with
  | normal =>
    cases done
    exact ⟨checked_get (guarded hit),_,_,_,h.allocate_fresh (pair x index),rfl,
      Heap.node_allocate ..,ArrayUpdate.invoke_iff.mp ran⟩
  | _ => cases done

theorem thrown_after_push (ok : invoke stop h fn = some (.throwValue (.object control),t)) :
    ∃ x idx, fn.args = [.object control,.primitive x,.primitive idx,.object source] ∧
      record h x idx = some t ∧ GeneratorMeta.strict (.primitive x) (.primitive stop) = true := by
  obtain ⟨_,_,rest⟩ := unpack ok
  split at rest
  next i x idx r eq =>
    obtain ⟨_,checks,afterGuard⟩ := unpack rest
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true (guarded checks)
    obtain ⟨_,put,last⟩ := unpack afterGuard
    split at last
    next yes => cases last; exact ⟨x,idx,eq,put,yes⟩
    next => cases last
  next => cases rest

theorem prepared (ok : f.begin h = true) :
    ArrayCallback.prepare (ops f) h request = some (.normal (loop f),h) := by
  obtain ⟨left,hit⟩ := Bool.and_eq_true_iff.mp ok
  have read : (ops f).base.get h source lengthKey = some (.normal (num f.size),h) :=
    get_iff.mp (checked_get hit)
  have measure : (ops f).base.convert h (num f.size) =
      some (.normal (ArraySearch.truncate (.ofNat f.size)),h) := rfl
  have box : ArraySearch.toObject (ops f).base h request.receiver = some (.normal source,h) := rfl
  have cap := of_decide_eq_true (Bool.and_eq_true_iff.mp left).2
  rw [ArrayCallback.captured box read measure,ArraySearch.length_nat cap]
  rfl
end JsProof.Test262.ArrayEdge
