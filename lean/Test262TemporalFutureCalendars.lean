import Test262TemporalCalendar

/-!
The pinned helper supplies the ordered input, independently of the list of
calendars recognized by a host. A bare name can fall back to AnnotationValue.
A template with a calendar annotation has no such alternative.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

def names : List String :=
  ["bangla","gujarati","kannada","marathi","odia","tamil","telugu","vikram"]

def calendars : List Text := names.map ascii

def annotationStart (zoned : Bool) :=
  if zoned then "1970-01-01[UTC][u-ca=" else "1970-01-01[u-ca="

def stamp (zoned : Bool) (x : Text) := ascii (annotationStart zoned) ++ x ++ ascii "]"

def rejected (x : Text) :=
  !CalendarId.mayResolve true x &&
  !CalendarId.mayResolve false (stamp false x) &&
  !CalendarId.mayResolve false (stamp true x)

theorem inventory : calendars.all rejected = true := by decide

theorem small : calendars.length ≤ Arrays.maxLength := by decide

variable {x : Text}

theorem bare (env : CalendarId.Host) (h : x ∈ calendars) :
    ¬CalendarId.Accepts env true x := by
  have no := (Values.checked_all _ _).mp inventory x h
  simp only [rejected,Bool.and_eq_true,Bool.not_eq_true'] at no
  exact CalendarId.denied no.1.1 env

theorem annotated (env : CalendarId.Host) (h : x ∈ calendars) (zoned : Bool) :
    ¬CalendarId.Accepts env false (stamp zoned x) := by
  have no := (Values.checked_all _ _).mp inventory x h
  simp only [rejected,Bool.and_eq_true,Bool.not_eq_true'] at no
  cases zoned
  · exact CalendarId.denied no.1.2 env
  · exact CalendarId.denied no.2 env

end JsProof.Test262.TemporalFuture
