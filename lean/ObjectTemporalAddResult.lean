import ObjectTemporalAddStep

/-!
A successful constrained addition returns the input family. For UTC
objects the epoch after the calendar shift is a witness for the exact
signed displacement in nanoseconds, including weeks and days.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Add
open Rounding (Civil orient utc Shift)
open Constrain (Returned finish count)

/-- ISODateWithinLimits uses NoonTimeRecord. Date additions shift
only whole days after the month step, so this time is retained even
on the first representable calendar day. A date-time carries its own
clock, where the first midnight is excluded. -/
def anchor : Payload → Option Civil
  | .date d => some ⟨d,{hour := 12}⟩
  | v => Rounding.civil v

theorem anchored (d : Date) :
    (anchor (.date d)).any (fun a => a.date.dateTime a.time) = d.date := rfl

def compute (v : Payload) (sub : Bool) (d : Duration) : Option Payload := do
  guard (v.valid && d.valid && usable v.family d)
  let a ← anchor v
  guard (a.date.dateTime a.time)
  let t ← advance v.family sub d a
  finish v.family t

structure Added (v : Payload) (sub : Bool) (d : Duration) (result : Payload) : Prop where
  start : v.valid = true
  operand : d.valid = true
  units : usable v.family d = true
  witness : ∃ a b t : Civil, anchor v = some a ∧ a.date.dateTime a.time = true ∧
    Record v.family a sub d b t ∧ Returned v.family t result

variable {v result : Payload} {d : Duration} {sub : Bool}

theorem computed (h : compute v sub d = some result) : Added v sub d result := by
  unfold compute at h
  obtain ⟨_,ready,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨a,origin,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨t,step,done⟩ := Assign.bind_some_iff.mp h
  obtain ⟨b,proof⟩ := record step
  unfold guard at ready valid
  split at ready
  · next ok =>
    split at valid
    · simp only [Bool.and_eq_true] at ok
      exact ⟨ok.1.1,ok.1.2,ok.2,a,b,t,origin,by assumption,proof,Constrain.returned_iff.mp done⟩
    · cases valid
  · cases ready

theorem Added.valid (h : Added v sub d result) : result.valid = true := by
  obtain ⟨_,_,_,_,_,_,out⟩ := h.witness
  exact out.valid

theorem Added.family (h : Added v sub d result) : result.family = v.family := by
  obtain ⟨_,_,_,_,_,_,out⟩ := h.witness
  exact out.family

theorem Added.zoned {i j : Int} (h : Added (.zonedUTC i) sub d (.zonedUTC j)) :
    ∃ a b : Civil, a.epoch = i ∧ Shift a 1 (count sub d) b ∧
      j - b.epoch = elapsed .zonedDateTime sub d ∧ validInstant j = true := by
  obtain ⟨a,b,t,origin,_,step,out⟩ := h.witness
  have left := Rounding.utc_exact (ns := i) (t := a) origin
  have right := Returned.utc out
  refine ⟨a,b,left.2,step.calendar,?_,right.2.2⟩
  rw [← right.2.1]
  exact step.rest

end JsProof.Objects.Temporal.Add
