import FlowTemporalRecordObserve

/-!
The result is calculated using the actual reading, method and peer.
Validity is checked before returning it. Each expected value is inspected
after return, so no expected value participates in finding the result.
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

open TemporalTextComposition (finish finish_iff finish_preserves)

def result (r : Realm) (s : Site) (b : Option Fixture) (j fn : ObjectId)
    (val : ISO.Reading) (step : TemporalRecord.Step) : Code S Unit :=
  seq (ensure (TemporalCalendar.legal s b step.attempt)) <|
  seq (ensure (decide (step.tests.isEmpty = false))) <|
  (pick (invoke s val b step.attempt)).bind fun answer =>
    seq (ensure answer.valid) <| seq (finish r answer) <|
      Flow.Series.compile (observe fn j answer) step.tests

def Report (r : Realm) (s : Site) (b : Option Fixture) (j fn : ObjectId)
    (val : ISO.Reading) (step : TemporalRecord.Step) (w t : World S) :=
  ∃ answer m, Passed s val b step answer ∧ TemporalText.Returned r w answer m ∧
    Sequence (Observed fn j answer) step.tests m t

theorem result_iff (bag : Stored r xs j w) (printer : Printable w r fn) :
    Runs sys (result r s b j fn val step) w () t ↔ Report r s b j fn val step w t := by
  rw [result,test_step,test_step,decide_eq_true_eq,Runs.bind_iff]
  constructor
  · rintro ⟨legal,tests,answer,_,computed,tail⟩
    obtain ⟨eq,rfl⟩ := pick_iff.mp computed
    rw [test_step,seq_iff] at tail
    obtain ⟨valid,_,returned,values⟩ := tail
    have got := finish_iff.mp returned
    have ext := finish_preserves got
    have seen := (readings_iff (bag.preserved ext) (printer.later ext)).mp values
    exact ⟨_,_,⟨legal,tests,eq,valid,(observations seen).2⟩,got,seen⟩
  · rintro ⟨_,_,passed,got,seen⟩
    have ext := finish_preserves got
    exact ⟨passed.legal,passed.tested,_,_,pick_iff.mpr ⟨passed.result,rfl⟩,
      test_step.mpr ⟨passed.valid,seq_iff.mpr ⟨_,finish_iff.mpr got,
        (readings_iff (bag.preserved ext) (printer.later ext)).mpr seen⟩⟩⟩

theorem report_frame (h : Report r s b j fn val step w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,got,seen⟩ := h
  cases (observations seen).1
  exact finish_preserves got

end JsProof.Test262.TemporalRecordComposition
