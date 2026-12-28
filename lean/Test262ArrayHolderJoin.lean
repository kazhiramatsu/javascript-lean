import Test262ArrayHolderCall

/-!
Array.prototype.toString dispatches to the inherited join method on
the actual output array. The output text follows from all its reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHolder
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
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (sum)
def joinOps : ArrayJoin.Ops State where
  base := ArrayZero.arrayOps.base
  text h x := do return (.normal (← ObjectBox.text x),h)

def join (n : Nat) (h : Memory) (self : V) : Option Reply :=
  (ArrayJoin.invoke joinOps h self .undef n).map
    (Outcome.map fun s => Value.primitive (.text s))

def dispatch (n : Nat) : ArrayJoin.Dispatch State where
  base := joinOps.base
  callable _ v := decide (v = .object joinId)
  intrinsic := .object intrinsic
  call h f self args := if f = .object joinId ∧ args = [] then join n h self else none

def stringify (n : Nat) (h : Memory) (i : ObjectId) : Option Reply := do
  guard (checkedField h i Conversion.toStringKey (.object arrayText))
  guard (checkedField h i ArrayJoin.joinKey (.object joinId))
  ArrayJoin.stringify (dispatch n) h (.object i)

variable {h t : Memory} {i : ObjectId} {n : Nat} {s : Text}

theorem joined (ok : stringify n h i = some (.normal (.primitive (.text s)),t)) :
    Get IteratorCells.invoke h i Conversion.toStringKey (.object i) h.nodes.length
      (.normal (.object arrayText),h) ∧
    Get IteratorCells.invoke h i ArrayJoin.joinKey (.object i) h.nodes.length
      (.normal (.object joinId),h) ∧
    ArrayJoin.Stringifies (dispatch n) h (.object i) (.normal (.primitive (.text s)),t) ∧
    ∃ work, ArrayJoin.Executes joinOps h (.object i) .undef (.normal s,t) work ∧ work ≤ n := by
  obtain ⟨_,text,rest⟩ := unpack ok
  obtain ⟨_,fn,ran⟩ := unpack rest
  have read := checked_get (guarded fn)
  refine ⟨checked_get (guarded text),read,ArrayJoin.stringify_iff.mp ran,?_⟩
  have box : ArraySearch.toObject (dispatch n).base h (.object i) = some (.normal i,h) := rfl
  have get : (dispatch n).base.get h i ArrayJoin.joinKey =
    some (.normal (.object joinId),h) := get_iff.mp read
  rw [ArrayJoin.selected box get rfl] at ran
  change join n h (.object i) = _ at ran
  obtain ⟨⟨result,_⟩,made,eq⟩ := Assign.map_some ran
  cases result <;> cases eq
  exact ArrayJoin.invoke_iff.mp made

theorem output_reads (ok : stringify n h i = some (.normal (.primitive (.text s)),t)) :
    ∃ plan start units,
      ArrayJoin.prepare joinOps h (.object i) .undef = some (.normal plan,start) ∧
      ArrayJoin.Picks joinOps plan.source start 0 units t ∧ units.length = plan.length ∧
      s = ArrayJoin.render plan.separator 0 [] units := by
  obtain ⟨_,run,_⟩ := (joined ok).2.2.2
  obtain ⟨plan,start,units,prepare,picks,len,_,result⟩ := ArrayJoin.normal_result run
  exact ⟨plan,start,units,prepare,picks,len,result⟩
end JsProof.Test262.ArrayHolder
