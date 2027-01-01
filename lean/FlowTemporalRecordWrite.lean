import FlowTemporalRecordCall

/-!
Reassign the calendar on the actual object with OrdinarySet. A successful
write with the refusing call interface cannot have used a setter. This
explains the universal call quantifier in Changed. The write changes an
existing heap node, but preserves any heap preceding this fresh record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

open TemporalWorld (refuse)
variable {next : Text}

theorem data_write {h k v receiver d heap}
    (done : Objects.Write (refuse (S := S)) h k v receiver d (.normal true,heap)) :
    ∀ call, Objects.Write call h k v receiver d (.normal true,heap) := by
  cases done with
  | absent ok => exact fun _ => .absent ok
  | data ok => exact fun _ => .data ok

def rewrite (j : ObjectId) (next : Text) : Code S Unit :=
  .read fun w =>
    match Objects.set refuse w.heap j Part.calendar.key (.primitive (.text next)) (.object j) 1 with
    | some (.normal true,h) => .write {w with heap := h} (.done ())
    | _ => .blocked "the calendar property was not updated"

theorem rewrite_iff : Runs sys (rewrite j next) w () t ↔ Changed j next w t := by
  rw [rewrite,Runs.read_iff]
  constructor
  · intro run
    cases eq : Objects.set refuse w.heap j Part.calendar.key (.primitive (.text next))
        (.object j) 1 with
    | none => rw [eq] at run; cases run
    | some value =>
      obtain ⟨status,heap⟩ := value
      rw [eq] at run
      cases status with
      | normal yes =>
        cases yes with
        | false => cases run
        | true =>
          cases Runs.write_iff.mp run
          obtain ⟨hit,search,data⟩ := Objects.set_iff.mpr eq
          exact ⟨fun call => ⟨hit,search,data_write data call⟩,rfl,rfl⟩
      | _ => cases run
  · rintro ⟨set,slots,sym⟩
    rw [Objects.set_iff.mp (set refuse)]
    change Runs sys (.write ⟨t.heap,w.internal,w.symbol⟩ (.done ())) w () t
    rw [← slots,← sym]
    exact .write .done

theorem rewrite_unique (left : Changed j next w u) (right : Changed j next w z) : u = z :=
  (TemporalWorld.deterministic (sys := TemporalWorld.system) (rewrite_iff.mpr left)
    (rewrite_iff.mpr right)).2

theorem write_frame (fresh : w.heap.node j = none) (ext : w.extendsHeap u)
    (bag : Stored r (withCalendar id xs) j u) (set : Changed j next u z) :
    w.extendsHeap z ∧ Stored r (withCalendar next (withCalendar id xs)) j z := by
  obtain ⟨_,made,frame,saved⟩ := alter fresh ext bag next
  cases rewrite_unique set made
  exact ⟨frame,saved⟩

end JsProof.Test262.TemporalRecordComposition
