import FlowClassPrivateOrderAssign
import Test262ClassPrivateOrderRest

/-! Array patterns allocate the array and its iterator. Object patterns
    carry the source identity only. All allocations precede extraction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open ClassPrivateFields.FieldFlow (allocate)

abbrev Origin := ObjectId × Option ObjectId

def cursor (arrayLike : Bool) (obj : Object) : ProgramStep Origin :=
  (allocate obj).bind fun src =>
  if arrayLike then (allocate {}).bind fun it => .done (src,some it)
  else .done (src,none)

def prepare (n : Nat) : Pattern → ProgramStep Origin
  | .element | .iterate => cursor true (array [num n])
  | .enumerate | .property => cursor false (one n)

def restCursor (arrayLike : Bool) :=
  cursor arrayLike (if arrayLike then array [] else {})

variable {α : Type} {b : α} {k : Origin → ProgramStep α}

theorem array_iff {xs} :
    Runs machine ((cursor true (array xs)).bind k) h b t ↔
      let c := arrayCursor xs h
      Runs machine (k (c.source,c.iterator)) c.heap b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,entry,last⟩
    rw [cursor,ClassPrivateFields.FieldFlow.allocate,allocate_step,ite_eq_left rfl,
      ClassPrivateFields.FieldFlow.allocate,allocate_step] at entry
    cases entry
    exact last
  · intro ran
    refine ⟨_,_,?_,ran⟩
    rw [cursor,ClassPrivateFields.FieldFlow.allocate,allocate_step,ite_eq_left rfl,
      ClassPrivateFields.FieldFlow.allocate,allocate_step]
    exact .done ..

theorem plain_iff {obj} :
    Runs machine ((cursor false obj).bind k) h b t ↔
      let c := plainCursor obj h
      Runs machine (k (c.source,c.iterator)) c.heap b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,entry,last⟩
    rw [cursor,ClassPrivateFields.FieldFlow.allocate,allocate_step,ite_eq_right (by decide)] at entry
    cases entry
    exact last
  · intro ran
    exact ⟨_,_,allocate_step.mpr (.done ..),ran⟩

theorem prepare_iff {mode n} :
    Runs machine ((prepare n mode).bind k) h b t ↔
      let c := Pattern.prepare n h mode
      Runs machine (k (c.source,c.iterator)) c.heap b t := by
  cases mode
  · exact array_iff
  · exact plain_iff
  · exact array_iff
  · exact plain_iff

theorem rest_cursor {arrayLike} :
    Runs machine ((restCursor arrayLike).bind k) h b t ↔
      let c := emptyCursor h arrayLike
      Runs machine (k (c.source,c.iterator)) c.heap b t := by
  cases arrayLike
  · exact plain_iff
  · exact array_iff

end JsProof.Test262.ClassPrivateOrder.OrderFlow
