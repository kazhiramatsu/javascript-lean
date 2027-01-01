import FlowTemporalCalendarEntry
import FlowTemporalCalendarArgument
import FlowTemporalCalendarFault
import FlowTemporalPath

/-!
Use the classified fault to construct the error and observe its
constructor in the same realm. A mismatch with the requested fault
blocks the assertion even if some other exception would be caught.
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

open TemporalInvalidComposition (test_step catchRange catch_iff)
open TemporalWorld (path path_step)
open TemporalTypes (Caught errors)

def expect (r : TemporalInvalid.Realm) (e : TypeErrorInfo) (env : CalendarId.Host)
    (field : Bool) (x : V) (expected : Fault) : Code S Unit :=
  (classify env field x).bind fun actual =>
    seq (catchRange (errors r e actual)) (ensure (decide (actual = expected)))

theorem expect_iff : Runs sys (expect r e env field x f) w () t ↔
    Failure env w field x f ∧ Caught r e w t f := by
  rw [expect,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,rest⟩
    obtain ⟨bad,rfl⟩ := classify_iff.mp ran
    obtain ⟨_,caught,checked⟩ := seq_iff.mp rest
    obtain ⟨eq,rfl⟩ := ensure_iff.mp checked
    cases of_decide_eq_true eq
    exact ⟨bad,catch_iff.mp caught⟩
  · rintro ⟨bad,caught⟩
    exact ⟨_,_,classify_iff.mpr ⟨bad,rfl⟩,seq_iff.mpr ⟨_,catch_iff.mpr caught,
      ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

def request (strict : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo) (env : CalendarId.Host)
    (p : TemporalCalendar.Program) (i : ObjectId) (x v : V) (step : Attempt) : Code S Unit :=
  seq (path strict {} r.root r.fn p.site.target) <|
  seq (ensure (r.calls r.fn)) <|
  seq (enter r p.site i v step) <|
  seq (locate x p.field v) (expect r e env p.field x p.fault)

theorem request_iff : Runs sys (request strict r e env p i x v step) w () t ↔
    Call strict r e env p i x v step w t := by
  rw [request,path_step,test_step,seq_iff,Call]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr enter_iff ?_
  rw [seq_iff]
  constructor
  · rintro ⟨_,read,check⟩
    obtain ⟨got,rfl⟩ := locate_iff.mp read
    exact ⟨got,expect_iff.mp check⟩
  · rintro ⟨got,check⟩
    exact ⟨_,locate_iff.mpr ⟨got,rfl⟩,expect_iff.mpr check⟩

theorem request_trace : Trace (request strict r e env p i x v step) w () t ↔
    Call strict r e env p i x v step w t := trace_iff.trans request_iff

theorem request_preserves (run : Call strict r e env p i x v step w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,entry,_,_,_,raised,_⟩ := run
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact World.append (enter_preserves entry) (World.push_preserves _ _ _)

theorem wrong_class {other : Fault} (fault : Failure env w field x other) (ne : other ≠ f) :
    ¬ Trace (expect r e env field x f) w () t :=
  fun h => ne (fault.unique (expect_iff.mp (trace_iff.mp h)).1)

end JsProof.Test262.TemporalCalendarComposition
