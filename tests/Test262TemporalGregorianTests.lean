import Test262TemporalGregorian
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalGregorian.Examples
open Objects.Temporal Gregorian

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const c=new Temporal.PlainDate(1999,5,4,\"gregory\");assert.sameValue(c.era,\"ce\");" = true := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(0,5,4,\"gregory\");assert.sameValue(c.era,\"bce\");" = true := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(-4,5,4,\"gregory\");assert.sameValue(c.eraYear,5);" = true := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(1n,\"UTC\",\"gregory\");assert.sameValue(x.eraYear,1970);" = true := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(0n,\"Europe/Madrid\",\"gregory\");assert.sameValue(x.timeZoneId,\"Europe/Madrid\");" = true := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(-1n,\"UTC\",\"gregory\");assert.sameValue(x.eraYear,1969);" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainMonthDay(4,2,\"gregory\",1972);assert.sameValue(x.calendarId,\"gregory\");" = true := by kernel_rfl
example : accepts "assert.sameValue(new Temporal.PlainYearMonth(1900,1,\"gregory\",1).eraYear,1900);" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDateTime(10,2,4,0,0,0,0,0,0,\"gregory\");assert.sameValue(x.eraYear,10);" = true := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(1999,5,4,\"gregory\");assert.sameValue(z.era,\"ce\");" = false := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(1999,5,4,\"gregory\");assert.sameValue(c.era,\"bce\");" = false := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(0,5,4,\"gregory\");assert.sameValue(c.era,\"ce\");" = false := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(1999,2,30,\"gregory\");assert.sameValue(c.era,\"ce\");" = false := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(1999,5,4,\"iso8601\");assert.sameValue(c.era,\"ce\");" = false := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(1999,5,4,\"hebrew\");assert.sameValue(c.era,\"ce\");" = false := by kernel_rfl
example : accepts "const c=new Temporal.PlainDate(1999,5,4,\"gregory\");assert.sameValue(c.era,\"ce\");const c=new Temporal.PlainDate(1999,5,4,\"gregory\");assert.sameValue(c.era,\"ce\");" = false := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(1,\"UTC\",\"gregory\");assert.sameValue(x.eraYear,1970);" = false := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(-1n,\"UTC\",\"gregory\");assert.sameValue(x.eraYear,1970);" = false := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(1n,\"Europe/Madrid\",\"gregory\");assert.sameValue(x.eraYear,1970);" = false := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(0n,\"Europe/Madrid\",\"gregory\");assert.sameValue(x.timeZoneId,\"UTC\");" = false := by kernel_rfl
example : accepts "const x=new Temporal.ZonedDateTime(0n,\"Invalid\",\"gregory\");assert.sameValue(x.timeZoneId,\"Europe/Madrid\");" = false := by kernel_rfl
example : accepts "let c=new Temporal.PlainDate(1999,5,4,\"gregory\");assert.sameValue(c.era,\"ce\");" = false := by kernel_rfl

end JsProof.Test262.TemporalGregorian.Examples

#print axioms JsProof.Objects.Temporal.Gregorian.supported
#print axioms JsProof.Objects.Temporal.Gregorian.current
#print axioms JsProof.Objects.Temporal.Gregorian.previous
#print axioms JsProof.Objects.Temporal.Gregorian.retained
#print axioms JsProof.Objects.Temporal.Gregorian.independent
#print axioms JsProof.Test262.TemporalGregorian.converted
#print axioms JsProof.Test262.TemporalGregorian.Converted.spec
#print axioms JsProof.Test262.TemporalGregorian.hit
#print axioms JsProof.Test262.TemporalGregorian.keep
#print axioms JsProof.Test262.TemporalGregorian.obtained
#print axioms JsProof.Test262.TemporalGregorian.verified
#print axioms JsProof.Test262.TemporalGregorian.nonempty
#print axioms JsProof.Test262.TemporalGregorian.prove
