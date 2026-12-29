import Test262TemporalFuture
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
namespace JsProof.Test262.TemporalFuture.Inspection
open Objects Objects.Temporal
open GeneratorMeta (ascii)

def checkedJS (src : String) := ((lexAll src).toOption.bind parse).map check

example : CalendarId.plausible (ascii "T12:43") = true := by kernel_rfl
example : CalendarId.plausible (ascii "t01") = true := by kernel_rfl
example : CalendarId.plausible (ascii "T1a") = false := by kernel_rfl
example : CalendarId.plausible (ascii "T") = false := by kernel_rfl
example : CalendarId.mayResolve true (ascii "tamil") = false := by kernel_rfl
example : CalendarId.mayResolve true (ascii "telugu") = false := by kernel_rfl
example : CalendarId.mayResolve true (ascii "iso8601") = true := by kernel_rfl
example : CalendarId.mayResolve false (ascii "1970-01-01[u-ca=gregory]") = true := by kernel_rfl

def each (args : String) :=
  "for(const calendar of TemporalHelpers.NotYetSupportedCalendars){" ++ args ++ "}"
def attempt (call : String) :=
  "assert.throws(RangeError,function(){" ++ call ++ ";},`${calendar} is not yet supported`);"
def bound := "const okDate=new Temporal.PlainDate(2012,2,29);"
def bag := "{day:23,month:3,year:2009,calendar}"
def stampJS := "`1970-01-01[u-ca=${calendar}]`"

example : checkedJS (each (attempt "new Temporal.PlainYearMonth(1986,7,calendar,6)")) =
    some true := by kernel_rfl
example : checkedJS (each (attempt "new Temporal.ZonedDateTime(37n,'UTC',calendar)")) =
    some true := by kernel_rfl
example : checkedJS (each (attempt ("Temporal.PlainDateTime.from(" ++ bag ++ ")"))) =
    some true := by kernel_rfl
example : checkedJS (bound ++ each (attempt "okDate.withCalendar(calendar)")) =
    some true := by kernel_rfl
example : checkedJS (bound ++ each (attempt ("okDate.equals(" ++ stampJS ++ ")"))) =
    some true := by kernel_rfl
example : checkedJS (bound ++ each (attempt ("Temporal.PlainDate.compare(" ++ stampJS ++ ",okDate)") ++
    attempt ("Temporal.PlainDate.compare(okDate," ++ bag ++ ")"))) = some true := by kernel_rfl

example : checkedJS (each (attempt "new Temporal.PlainDate(1970,1,calendar,1)")) =
    some false := by kernel_rfl
example : checkedJS (each (attempt "new Temporal.PlainTime(0,0,calendar)")) =
    some false := by kernel_rfl
example : checkedJS (each (attempt "Temporal.PlainDate.from({calendar:'iso8601',calendar})")) =
    some false := by kernel_rfl
example : checkedJS (each (attempt "Temporal.PlainDate.from(`1970-01-01[u-ca=${absent}]`)")) =
    none := by kernel_rfl
example : checkedJS (each (attempt "Temporal.ZonedDateTime.from(`1970-01-01[u-ca=${calendar}]`)")) =
    some false := by kernel_rfl
example : checkedJS (each (attempt "okDate.withCalendar(calendar)")) = none := by kernel_rfl
example : checkedJS (bound ++ each (attempt ("Temporal.PlainDateTime.compare(okDate," ++ bag ++ ")"))) =
    some false := by kernel_rfl
example : checkedJS (bound ++ each (attempt "okDate.withCalendar(calendar)") ++ "throw 1;") =
    none := by kernel_rfl

end JsProof.Test262.TemporalFuture.Inspection

#print axioms JsProof.Test262.TemporalFuture.inventory
#print axioms JsProof.Test262.TemporalFuture.small
#print axioms JsProof.Test262.TemporalFuture.bare
#print axioms JsProof.Test262.TemporalFuture.annotated
#print axioms JsProof.Test262.TemporalFuture.parse
#print axioms JsProof.Test262.TemporalFuture.checked
#print axioms JsProof.Test262.TemporalFuture.Live.resolved
#print axioms JsProof.Test262.TemporalFuture.Live.lookup
#print axioms JsProof.Test262.TemporalFuture.Live.caught
#print axioms JsProof.Test262.TemporalFuture.Example.live
#print axioms JsProof.Test262.TemporalFuture.arguments
#print axioms JsProof.Test262.TemporalFuture.position
#print axioms JsProof.Test262.TemporalFuture.entry
#print axioms JsProof.Test262.TemporalFuture.setup
#print axioms JsProof.Test262.TemporalFuture.call
#print axioms JsProof.Test262.TemporalFuture.walk
#print axioms JsProof.Test262.TemporalFuture.body
#print axioms JsProof.Test262.TemporalFuture.verified
#print axioms JsProof.Test262.TemporalFuture.realized
#print axioms JsProof.Test262.TemporalFuture.pass
