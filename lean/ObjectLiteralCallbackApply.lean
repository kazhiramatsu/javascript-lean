import ObjectLiteralCallbackInvoke

/-! Transfer the output bound to every intermediate concatenation
including the callback result itself. Built records precisely one
strict invocation per selected position and leaves the heap intact. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCallback
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open Replacement (assemble gap applyText positions)
open Functional (Built Executed)

variable {S : Type} {b : Body} {s q pre : Text} {cursor start : Nat} {is : List Nat}

theorem parts {x y : Text} (ok : Text.Representable (x ++ y)) :
    Text.Representable x ∧ Text.Representable y := by
  have valid := Text.valid_append.mp ok.1
  have size := ok.2
  rw [List.length_append] at size
  exact ⟨⟨valid.1,Nat.le_trans (Nat.le_add_right _ _) size⟩,
    valid.2,Nat.le_trans (Nat.le_add_left _ _) size⟩

theorem built (id : ObjectId) (h : Heap S) (room : s.length ≤ ArraySearch.limit)
    (steps : Matches s q .all start is)
    (valid : Text.Representable (pre ++ assemble s q b.template cursor is)) :
    Built (methods id b) (job id s q) h pre cursor is
      ⟨.normal (pre ++ assemble s q b.template cursor is),h,is⟩ := by
  induction is generalizing start pre cursor with
  | nil => exact .done valid
  | cons i rest ih =>
    cases steps with
    | more first tail =>
      rw [assemble,← List.append_assoc,← List.append_assoc] at valid ⊢
      have front := (parts valid).1
      have value := (parts front).2
      exact .step (applied (b := b) id h room first.2.1 value) front (ih tail valid)

def trace (h : Heap S) (s q text : Text) : Functional.Trace S :=
  ⟨.normal text,h,positions .all s q⟩

theorem callbacks (id : ObjectId) (h : Heap S) (input : Text.Representable s)
    (search : Text.Representable q) (output : Text.Representable (applyText .all s q b.template)) :
    Executed (methods id b) .all (job id s q) h
      (trace h s q (applyText .all s q b.template)) :=
  ⟨decide_eq_true rfl,input,search,_,Replacement.correct .all s q,
    built (pre := []) (cursor := 0) (b := b) id h input.2 (Replacement.correct .all s q) output⟩

theorem same_result (id : ObjectId) (h : Heap S) (input : Text.Representable s)
    (search : Text.Representable q) (output : Text.Representable (applyText .all s q b.template))
    {out : Functional.Trace S} :
    Executed (methods id b) .all (job id s q) h out ↔
      out = trace h s q (applyText .all s q b.template) := by
  have success := callbacks (b := b) id h input search output
  constructor
  · intro ok
    exact Option.some.inj ((Functional.run_iff.mpr ok).symm.trans (Functional.run_iff.mpr success))
  · rintro rfl
    exact success

end JsProof.Objects.LiteralCallback
