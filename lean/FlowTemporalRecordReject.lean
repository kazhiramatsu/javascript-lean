import FlowTemporalRecordWrite
import FlowTemporalCalendarHost
import FlowTemporalInvalidThrow

/-!
The maximal host contains exactly the allowed calendar names. Failure
against it is equivalent to failure for every permitted host, even
outside the sufficient negative test in Change.check. The subsequent
operation must read the new calendar and catch a fresh RangeError.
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

open TemporalWorld (path path_step)
open TemporalInvalidComposition (catchRange catch_iff)
open TemporalCalendarComposition (resolves resolves_iff)
variable {next : Text}

def rejected (id : Text) : Bool := !resolves CalendarId.all true id

theorem rejected_iff : rejected id = true ↔
    ∀ env : CalendarId.Host, ¬ CalendarId.Accepts env true id := by
  rw [rejected,Bool.not_eq_true']
  constructor
  · intro no env ok
    obtain ⟨name,src,found⟩ := ok
    have yes : resolves CalendarId.all true id = true :=
      resolves_iff.mpr ⟨name,src,env.upper _ found⟩
    rw [yes] at no
    cases no
  · intro no
    exact Bool.eq_false_iff.mpr (fun ok => no _ (resolves_iff.mp ok))

def reject (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (b : Option Fixture)
    (i j : ObjectId) (next : Text) (a : Attempt) : Code S Unit :=
  seq (path strict {} r.root r.fn s.target) <| seq (ensure (r.calls r.fn)) <|
  seq (entry r s b i j a) <| seq (calendar j next) <|
  seq (ensure (rejected next)) (catchRange (TemporalTypes.errors r e .range))

theorem reject_iff : Runs sys (reject strict r e s b i j next a) w () t ↔
    Reject strict r e s b i j next a w t := by
  rw [reject,path_step,test_step,seq_iff,Reject]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr entry_iff ?_
  rw [seq_iff]
  constructor
  · rintro ⟨_,read,after⟩
    obtain ⟨plain,hit,rfl⟩ := calendar_iff.mp read
    obtain ⟨no,raised⟩ := test_step.mp after
    exact ⟨plain,hit,rejected_iff.mp no,catch_iff.mp raised⟩
  · rintro ⟨plain,hit,no,raised⟩
    exact ⟨_,calendar_iff.mpr ⟨plain,hit,rfl⟩,
      test_step.mpr ⟨rejected_iff.mpr no,catch_iff.mpr raised⟩⟩

theorem reject_frame (h : Reject strict r e s b i j next a w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,eval,_,_,_,_,raised,_⟩ := h
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact World.append (entry_frame eval) (World.push_preserves _ _ _)

def retest (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (b : Option Fixture)
    (i j : ObjectId) : Option Change → Code S Unit
  | none => .done ()
  | some c => seq (rewrite j c.text) <|
      Flow.Series.compile (reject strict r e s b i j c.text) c.checks

theorem retest_iff {change : Option Change} :
    Runs sys (retest strict r e s b i j change) w () t ↔
      Retest strict r e s b i j w t change := by
  cases change with
  | none => exact Runs.done_iff.trans ⟨And.right,fun eq => ⟨rfl,eq⟩⟩
  | some c =>
    rw [retest,seq_iff,Retest]
    exact exists_congr fun _ => and_congr rewrite_iff
      (series_iff reject_frame (fun _ => reject_iff))

theorem retest_frame {change : Option Change} (fresh : w.heap.node j = none)
    (ext : w.extendsHeap u) (bag : Stored r (withCalendar id xs) j u)
    (h : Retest strict r e s b i j u z change) : w.extendsHeap z := by
  cases change with
  | none => change u = z at h; cases h; exact ext
  | some c =>
    obtain ⟨_,set,steps⟩ := h
    exact World.append (write_frame fresh ext bag set).1 (series_frame reject_frame steps)

end JsProof.Test262.TemporalRecordComposition
