import Test262TemporalEnd
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.TemporalEnd.Control
open Objects.Temporal Objects.Temporal.Civil

def accepts (source : String) :=
  match lexAll source with
  | .ok ts => (parse ts).any check
  | .error _ => false

def sample (family time policy final : String) (limit year : Nat) :=
  "const calendar='gregory'; const options={overflow:'reject'}; const year=" ++ toString year ++ ";" ++
  "for (var month=1;month<" ++ toString limit ++ ";month++) {" ++
  "const date=Temporal." ++ family ++ ".from({year,month,day:1,calendar" ++ time ++ "});" ++
  "const daysInMonth=date.daysInMonth;" ++
  "const oneDayPastMonthEnd=date.with({day:daysInMonth+1}" ++ policy ++ ");" ++
  "assert.sameValue(oneDayPastMonthEnd.day," ++ final ++ ");" ++
  "assert.throws(RangeError,()=>date.with({day:daysInMonth+1},options));}"

def date (n y : Nat) := sample "PlainDate" "" "" "daysInMonth" n y

theorem leap : accepts (date 4 2000) = true := by kernel_rfl
theorem century : accepts (date 4 2100) = true := by kernel_rfl
theorem noMonth : accepts (date 1 2000) = false := by kernel_rfl
theorem invalidMonth : accepts (date 14 2000) = false := by kernel_rfl
theorem changed : accepts (sample "PlainDate" "" "" "31" 4 2000) = false := by kernel_rfl
theorem mistakenReject : accepts (sample "PlainDate" "" ",options" "daysInMonth" 4 2000) = false :=
  by kernel_rfl
theorem zoned : accepts (sample "ZonedDateTime" ",hour:12,minute:34,timeZone:'UTC'" ""
    "daysInMonth" 3 2028) = true := by kernel_rfl
theorem wrongClock : accepts (sample "PlainDateTime" ",hour:11,minute:34" "" "daysInMonth" 3 2028)
    = false := by kernel_rfl
theorem noDay : accepts (sample "PlainYearMonth" "" "" "daysInMonth" 3 2028) = false := by kernel_rfl

end JsProof.Test262.TemporalEnd.Control

#print axioms JsProof.Test262.TemporalEnd.getter
#print axioms JsProof.Test262.TemporalEnd.Example.valid
#print axioms JsProof.Test262.TemporalEnd.days
#print axioms JsProof.Test262.TemporalEnd.readBack
#print axioms JsProof.Test262.TemporalEnd.create
#print axioms JsProof.Test262.TemporalEnd.closed
#print axioms JsProof.Test262.TemporalEnd.fixed
#print axioms JsProof.Test262.TemporalEnd.getters
#print axioms JsProof.Test262.TemporalEnd.verified
#print axioms JsProof.Test262.TemporalEnd.pass
#print axioms JsProof.Test262.TemporalEnd.Control.leap
#print axioms JsProof.Test262.TemporalEnd.Control.century
#print axioms JsProof.Test262.TemporalEnd.Control.noMonth
#print axioms JsProof.Test262.TemporalEnd.Control.invalidMonth
#print axioms JsProof.Test262.TemporalEnd.Control.changed
#print axioms JsProof.Test262.TemporalEnd.Control.mistakenReject
#print axioms JsProof.Test262.TemporalEnd.Control.zoned
#print axioms JsProof.Test262.TemporalEnd.Control.wrongClock
#print axioms JsProof.Test262.TemporalEnd.Control.noDay
