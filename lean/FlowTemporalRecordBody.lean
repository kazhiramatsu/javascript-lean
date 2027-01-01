import FlowTemporalRecordReject

/-!
Allocate the calendar-bearing object once per input. Run every successful
call against that identity, then optionally change the calendar and
perform the negative tests. The reset point for the frame claim is the
world before the allocation, since the new object may be mutated.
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

open TemporalFields (build build_iff retained)
variable {v : V}

def body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalRecord.Program)
    (i fn : ObjectId) (id : Text) : Code S Unit :=
  (build r (withCalendar id p.fields)).bind fun j =>
    seq (Flow.Series.compile (call strict r p.site p.binding i j fn p.fields id) p.steps)
      (retest strict r e p.site p.binding i j p.change)

theorem body_iff (printer : Printable w r fn) :
    Runs sys (body strict r e p i fn id) w () z ↔ Body strict r e p i fn id w z := by
  rw [body,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,made,tail⟩
    have own := build_iff.mp made
    obtain ⟨ext,slot⟩ := retained own
    obtain ⟨_,calls,endTest⟩ := seq_iff.mp tail
    exact ⟨_,_,_,own,(calls_iff slot (printer.later ext)).mp calls,retest_iff.mp endTest⟩
  · rintro ⟨_,_,_,made,calls,endTest⟩
    obtain ⟨ext,slot⟩ := retained made
    exact ⟨_,_,build_iff.mpr made,seq_iff.mpr
      ⟨_,(calls_iff slot (printer.later ext)).mpr calls,retest_iff.mpr endTest⟩⟩

theorem body_frame (ran : Body strict r e p i fn id w z) : w.extendsHeap z := by
  obtain ⟨_,_,_,made,calls,endTest⟩ := ran
  obtain ⟨ext,slot⟩ := retained made
  have more := series_frame call_frame calls
  exact retest_frame made.1 (World.append ext more) (slot.preserved more) endTest

def asText : V → Option Text
  | .primitive (.text value) => some value
  | _ => none

theorem text_iff : asText v = some id ↔ v = TemporalRecord.text id := by
  constructor
  · intro got
    cases v with
    | primitive x => cases x <;> cases got; rfl
    | _ => cases got
  · intro eq; rw [eq]; rfl

def item (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalRecord.Program)
    (i fn : ObjectId) (x : V) : Code S Unit :=
  (pick (asText x)).bind (body strict r e p i fn)

theorem item_iff (printer : Printable w r fn) :
    Runs sys (item strict r e p i fn v) w () z ↔ Item strict r e p i fn v w z := by
  rw [item,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,ran⟩
    obtain ⟨val,rfl⟩ := pick_iff.mp got
    exact ⟨_,text_iff.mp val,(body_iff printer).mp ran⟩
  · rintro ⟨id,shape,ran⟩
    exact ⟨id,_,pick_iff.mpr ⟨text_iff.mpr shape,rfl⟩,(body_iff printer).mpr ran⟩

theorem item_frame (h : Item strict r e p i fn v w z) : w.extendsHeap z := by
  obtain ⟨_,_,ran⟩ := h
  exact body_frame ran

end JsProof.Test262.TemporalRecordComposition
