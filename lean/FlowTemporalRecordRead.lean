import FlowTemporalRecordEntry
import FlowTemporalFieldsBag

/-!
A read starts with the unbranded receiver and calendar slot. Only a
recognized spelling unlocks the family-specific field walk. The inverse
direction covers all four accepted ISO input families and bare names.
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

open CalendarId (extracted Recognized fromDate)
open TemporalFields (proceed proceed_iff unbranded unbranded_iff)
open TemporalWorld (checkAt checkAt_iff)

theorem extracted_iff : extracted id = true ↔ Recognized id := by
  refine ⟨CalendarId.recognized,?_⟩
  intro ok
  cases ok with
  | bare pre value same =>
    rw [extracted,pre,value,decide_eq_true same]; rfl
  | @calendar a f v pre family parsed tag zone same =>
    have got : fromDate id f = true := by
      rw [fromDate,parsed.run,tag,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
        decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨rfl,zone.imp_left Option.isNone_iff_eq_none.mpr,same⟩
    rw [extracted,ite_eq_left pre,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
    rcases family with rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl got))
    · exact .inl (.inl (.inr got))
    · exact .inl (.inr got)
    · exact .inr got

def calendar (j : ObjectId) (id : Text) : Code S Unit :=
  seq (unbranded j) (checkAt 2 j Part.calendar.key (TemporalTypes.readValue (some (.text id))))

theorem calendar_iff : Runs sys (calendar j id) w () t ↔
    w.internal j = none ∧ TemporalTypes.Seen w j .calendar (some (.text id)) ∧ w = t := by
  rw [calendar,seq_iff]
  constructor
  · rintro ⟨_,h,got⟩
    obtain ⟨none,rfl⟩ := unbranded_iff.mp h
    exact ⟨none,checkAt_iff.mp got⟩
  · rintro ⟨none,h,rfl⟩
    exact ⟨_,unbranded_iff.mpr ⟨none,rfl⟩,checkAt_iff.mpr ⟨h,rfl⟩⟩

def fields (j : ObjectId) (f : Family) (xs : Bag) (id : Text) : Code S Unit :=
  seq (calendar j id) <| seq (ensure (extracted id)) <|
    proceed j (withCalendar id xs) (TemporalTypes.fields false f)

theorem fields_iff : Runs sys (fields j f xs id) w () t ↔
    TemporalRecord.Read w j f xs id ∧ w = t := by
  rw [fields,seq_iff]
  constructor
  · rintro ⟨_,h,got⟩
    obtain ⟨plain,seen,rfl⟩ := calendar_iff.mp h
    rw [test_step,extracted_iff,proceed_iff] at got
    exact ⟨⟨plain,seen,got.1,got.2.1⟩,got.2.2⟩
  · rintro ⟨⟨plain,seen,ok,read⟩,rfl⟩
    exact ⟨_,calendar_iff.mpr ⟨plain,seen,rfl⟩,
      test_step.mpr ⟨extracted_iff.mpr ok,proceed_iff.mpr ⟨read,rfl⟩⟩⟩

def convert (j : ObjectId) (f : Family) (xs : Bag) (id : Text) : Code S ISO.Reading :=
  seq (fields j f xs id) (pick (decode f xs))

theorem convert_iff : Runs sys (convert j f xs id) w val t ↔
    TemporalRecord.Read w j f xs id ∧ Decoded f xs val ∧ w = t := by
  rw [convert,seq_iff]
  constructor
  · rintro ⟨_,h,got⟩
    obtain ⟨seen,rfl⟩ := fields_iff.mp h
    obtain ⟨ok,eq⟩ := pick_iff.mp got
    exact ⟨seen,decoded ok,eq⟩
  · rintro ⟨seen,ok,rfl⟩
    exact ⟨_,fields_iff.mpr ⟨seen,rfl⟩,pick_iff.mpr ⟨ok.run,rfl⟩⟩

end JsProof.Test262.TemporalRecordComposition
