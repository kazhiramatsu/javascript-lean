import Test262TemporalOrdinalReject

/-!
Each exception must be due to the absence of the source code in
the new year. Prove the original ordinal and day by reading the stored
ISO payload, including the receiver's default or supplied hour in UTC.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOrdinal
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

def verify (p : Program) : Bool :=
  match createDate p.params.system p.params.kind p.toInput.fields, period p.period with
  | some v, some d =>
    decide (p.hour.getD 0 < 24) && (payload p v).valid && missing p.params v p.sub d &&
    p.duration.duration.valid && missing p.params v p.sub p.duration
  | _,_ => false

variable {S : Type} {p : Program} {v : DateValue} {d : Amount}

structure Facts (p : Program) (v : DateValue) (d : Amount) : Prop where
  built : createDate p.params.system p.params.kind p.toInput.fields = some v
  within : p.hour.getD 0 < 24
  valid : (payload p v).valid
  parse : Parsed p.period d
  first : Missing p.params v p.sub d
  duration : p.duration.duration.valid
  second : Missing p.params v p.sub p.duration

theorem facts (ok : verify p) : ∃ v d, Facts p v d := by
  unfold verify at ok
  split at ok
  · next v d built dec =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨within,valid⟩,a⟩,b⟩,c⟩ := ok
    exact ⟨v,d,built,of_decide_eq_true within,valid,parsed dec,absent a,b,absent c⟩
  · contradiction

def namedDay (p : Program) (v : DateValue) :=
  (CalendarYear.dayOf (payload p v)).bind v.calendarYear.atDay

theorem recovered (h : Facts p v d) :
    namedDay p v = some (v.place.month,v.place.day) ∧
    v.place.year = p.year ∧ v.place.month = p.month ∧ v.place.day = 1 := by
  have result := (created h.built).2
  refine ⟨?_,?_,?_,?_⟩
  · unfold namedDay payload
    rw [sameDay _ _ h.within]
    exact result.projection.inverse
  · have yr := result.arithmetic
    exact (of_decide_eq_true (show decide (p.year = v.place.year) from yr)).symm
  · have mo := result.month
    exact (of_decide_eq_true (show decide (p.month = v.place.month) from mo)).symm
  · have dy := result.day
    unfold Fields.resolveDay at dy
    split at dy
    · exact (Option.some.inj dy).symm
    · next ne =>
      simp only [Fields.prepare,Input.fields,ne,ite_false] at dy
      exact (Option.some.inj dy).symm

end JsProof.Test262.TemporalOrdinal
