import Test262IntlDateCalendar

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateCalendar.Checks
open Objects Values


open Intl.DateCalendar

open Intl.Options (ascii)
def src := ascii "1970-01-01T00:00:00+00:00[UTC]"
def other := ascii "2000-02-29T12:34:56-05:00[America/New_York]"

example : verify ⟨src,other,false,false⟩ = true := by rfl
example : verify ⟨src,other,true,true⟩ = true := by rfl
example : verify ⟨src,ascii "2001-02-29T12:34:56-05:00[America/New_York]",false,false⟩ =
    false := by rfl
example : verify ⟨src,ascii "2000-02-29T12:34:56-05:99[America/New_York]",false,false⟩ =
    false := by rfl
example : shape (ascii "1999-12-31T00:00:00Z[UTC]") = false := by rfl
example : Temporal.CalendarId.minimal.has japanese = false := by rfl
example : Temporal.CalendarId.all.has japanese = true := by rfl

def wallExample := ascii "1970-01-01T00:00:00-05:00[America/New_York]"
example : Temporal.ISO.convert .dateTime wallExample =
    some ⟨.dateTime ⟨1970,1,1⟩ {},.utc⟩ := by rfl
example : Temporal.ISO.convert .instant wallExample =
    some ⟨.instant 18000000000000,.utc⟩ := by rfl

def good : Program := ⟨src,other,true,false⟩
theorem path : CalendarChecks good :=
  (verified (p:=good) rfl).claims

theorem japanese_continues {s a p l r host active} (ok : Failure s a p l r host active)
    (ops : Strings.Ops Nat) :
    ¬ CalendarError (s.changed proto l r) s.fresh (s.pair proto l r).fresh 11
      IntlDateKind.brand japanese error := by
  intro bad
  have agree := ok.other Unit ops (fun _ _ _ => none)
  have reject := bad.hit Unit ops (fun _ _ _ => none)
  have eq := agree.symm.trans reject
  cases eq

def changed (next : String) :=
  "assert.throws(RangeError,()" ++ next ++
    "=>dtf.formatRange(Temporal.PlainDate.from(t1),Temporal.PlainDate.from(t2)" ++
    ".withCalendar('japanese')));"

def check (s : String) :=
  match lexAll s with
  | .ok ts => (assertion false true ts).isSome
  | _ => false
example : check (changed " ") = true := by rfl
example : check (changed "/*\n*/") = false := by rfl

#print axioms JsProof.Test262.IntlDateCalendar.passBoth
#print axioms JsProof.Test262.IntlDateCalendar.Checks.path
#print axioms JsProof.Test262.IntlDateCalendar.Checks.japanese_continues
#print axioms JsProof.Objects.Intl.DateCalendar.Calendar.mixed
end JsProof.Test262.IntlDateCalendar.Checks
