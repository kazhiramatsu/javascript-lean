import Test262TemporalCalendar
import FlowTemporalInvalidMember

/-!
Comparisons evaluate the other operand in the specified position.
Member calls check that the receiver accepts this actual argument.
Attempts not represented by an entry rule have no successful trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

open TemporalInvalidComposition (test_step comparison comparison_iff member member_step gate gate_iff
  prior_preserves operand_preserves)
variable {s : Site}

def enter (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId) (v : V) : Attempt → Code S Unit
  | .direct => ensure (decide (s.op = .fromString))
  | .compare first other => comparison r s i first other
  | .receiver => seq (ensure s.op.proto) (seq (member r s i) (gate s i [v]))
  | .plainTimeBag | .offset _ => .blocked "unsupported calendar argument"

theorem enter_iff : Runs sys (enter r s i v step) w () t ↔ Entry r s w i v step t := by
  constructor
  · intro ran
    cases step with
    | direct =>
      obtain ⟨op,rfl⟩ := ensure_iff.mp ran
      exact .direct (of_decide_eq_true op)
    | compare =>
      cases (comparison_iff (x := [])).mp ran with
      | compare op got ready made => exact .compare op got ready made
    | receiver =>
      obtain ⟨proto,next⟩ := test_step.mp ran
      obtain ⟨found,tail⟩ := member_step.mp next
      obtain ⟨gate,rfl⟩ := gate_iff.mp tail
      exact .member proto found gate
    | plainTimeBag | offset => cases ran
  · intro h
    cases h with
    | direct op => exact ensure_iff.mpr ⟨decide_eq_true op,rfl⟩
    | compare op got ready made => exact (comparison_iff (x := [])).mpr (.compare op got ready made)
    | member proto found gate =>
      exact test_step.mpr ⟨proto,member_step.mpr ⟨found,gate_iff.mpr ⟨gate,rfl⟩⟩⟩

theorem enter_preserves (h : Entry r s w i v step t) : w.extendsHeap t := by
  cases h with
  | direct | member => exact World.unchanged _
  | compare _ got _ made => exact World.append (operand_preserves got) (prior_preserves made)

end JsProof.Test262.TemporalCalendarComposition
