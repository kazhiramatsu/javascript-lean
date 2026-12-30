import ObjectTemporalDateSyntax
import ObjectAssignPlan

/-!
Basic dates consume the entire four-digit or signed six-digit year,
month and day without separators. A following time and its numeric
offset can independently use the basic or extended syntax.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CalendarInput
open Values (Number Text)

structure Stamp where
  date : Date
  time : Time
  offset : ISO.Offset
  deriving Repr

def separator : Text → Option Text
  | 84::tail | 116::tail | 32::tail => some tail
  | _ => none

def basic (s : Text) : Option Stamp := do
  let (y,t) ← ISO.year s
  let (m,t) ← ISO.two t
  let (d,t) ← ISO.two t
  let date := Date.mk y m d
  guard date.valid
  let (time,t) ← ISO.clock true (← separator t)
  let offset ← ISO.offset t
  return ⟨date,time,offset⟩

structure BasicDate (s : Text) (v : Stamp) : Prop where
  parsed : ∃ a b c d e,
    ISO.year s = some (v.date.year,a) ∧ ISO.two a = some (v.date.month,b) ∧
    ISO.two b = some (v.date.day,c) ∧ separator c = some d ∧
    ISO.clock true d = some (v.time,e) ∧ ISO.offset e = some v.offset
  valid : v.date.valid = true

theorem basicDate {s : Text} {v : Stamp} (h : basic s = some v) : BasicDate s v := by
  unfold basic at h
  obtain ⟨⟨y,t⟩,a,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨m,u⟩,b,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨d,z⟩,c,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,step,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨time,last⟩,read,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,off,h⟩ := Assign.bind_some_iff.mp h
  cases h
  unfold guard at valid
  split at valid
  · exact ⟨⟨_,_,_,_,_,a,b,c,step,read,off⟩,by assumption⟩
  · cases valid

end JsProof.Objects.Temporal.CalendarInput
