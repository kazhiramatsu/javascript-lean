import Test262TemporalFault
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5500000
set_option maxRecDepth 32000
namespace JsProof.Test262.TemporalFault.Tests

def accepts (src : String) : Bool := Id.run do
  let .ok ts := lexAll src | return false
  let some p := parse ts | return false
  return check p

def absent (name : String) :=
  "assert.throws(" ++ name ++ ", () => Temporal.PlainDate.from(" ++
    "{calendar:'gregory',day:2,year:undefined,month:3,monthCode:'M01'}));"

theorem required_first : accepts (absent "TypeError") := by kernel_rfl
theorem not_range : accepts (absent "RangeError") = false := by kernel_rfl

def shifted (code : String) :=
  "assert.throws(RangeError, () => Temporal.PlainYearMonth.from(" ++
    "{calendar:'chinese',year:2020,month:5,monthCode:'" ++ code ++ "'}));"

theorem leap_conflict : accepts (shifted "M05") := by kernel_rfl
theorem same_ordinal : accepts (shifted "M04L") = false := by kernel_rfl

def date (v : String) :=
  "const zonedDateTime = Temporal.ZonedDateTime.from(" ++
    "{calendar:'japanese',timeZone:'Asia/Tokyo',year:2022,month:4,day:22,hour:2});" ++
  "assert.throws(TypeError, () => zonedDateTime.with({era:'reiwa',eraYear:undefined,month:13}));" ++
  "assert.throws(RangeError, () => zonedDateTime.with({day:31}" ++ v ++ "));"

theorem rejected : accepts (date ", {overflow:'reject'}") := by kernel_rfl
theorem constrained : accepts (date "") = false := by kernel_rfl

theorem duplicate : accepts
    "assert.throws(TypeError,()=>Temporal.PlainYearMonth.from({calendar:'gregory',year:undefined,year:1}));"
    = false := by kernel_rfl
theorem unknown_year : accepts
    "assert.throws(RangeError,()=>Temporal.PlainYearMonth.from({calendar:'chinese',year:5000,month:16},{overflow:'reject'}));"
    = false := by kernel_rfl

end JsProof.Test262.TemporalFault.Tests

#print axioms JsProof.Objects.Temporal.Civil.Fault.disagree
#print axioms JsProof.Objects.Temporal.Civil.Fault.conflict
#print axioms JsProof.Objects.Temporal.Civil.Fault.classified
#print axioms JsProof.Objects.Temporal.Civil.Fault.priority
#print axioms JsProof.Objects.Temporal.Civil.Fault.Fails.unique
#print axioms JsProof.Test262.TemporalFault.descriptor
#print axioms JsProof.Test262.TemporalFault.read
#print axioms JsProof.Test262.TemporalFault.make
#print axioms JsProof.Test262.TemporalFault.family
#print axioms JsProof.Test262.TemporalFault.Ready.kept
#print axioms JsProof.Test262.TemporalFault.Ready.back
#print axioms JsProof.Test262.TemporalFault.bound
#print axioms JsProof.Test262.TemporalFault.start
#print axioms JsProof.Test262.TemporalFault.settings
#print axioms JsProof.Test262.TemporalFault.step
#print axioms JsProof.Test262.TemporalFault.run
#print axioms JsProof.Test262.TemporalFault.verified
#print axioms JsProof.Test262.TemporalFault.pass
#print axioms JsProof.Test262.TemporalFault.Tests.required_first
#print axioms JsProof.Test262.TemporalFault.Tests.not_range
#print axioms JsProof.Test262.TemporalFault.Tests.leap_conflict
#print axioms JsProof.Test262.TemporalFault.Tests.same_ordinal
#print axioms JsProof.Test262.TemporalFault.Tests.rejected
#print axioms JsProof.Test262.TemporalFault.Tests.constrained
#print axioms JsProof.Test262.TemporalFault.Tests.duplicate
#print axioms JsProof.Test262.TemporalFault.Tests.unknown_year
