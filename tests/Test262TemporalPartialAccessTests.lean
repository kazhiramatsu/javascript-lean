import Test262TemporalPartialAccess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalPartialAccess.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = true := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainTimeISO(),Temporal.Now.plainDateTimeISO(),Temporal.ZonedDateTime.from('2010-01-01T00:00[UTC]'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = true := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.PlainYearMonth.from('2001-06'),Temporal.PlainMonthDay.from('12-25'),Temporal.PlainDateTime.from('2024-02-29T10:00'),Temporal.PlainDate.from('2024-02-29'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = true := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.instant(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('24:00'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'x',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw\nnew Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()\n=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(dt),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(RangeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst value = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of value) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst Object = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of Object) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst TypeError = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of TypeError) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst Test262Error = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of Test262Error) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst Temporal = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of Temporal) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst dt = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of dt) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst assert = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of assert) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}" = false := by kernel_rfl
example : accepts "const dt = new Temporal.PlainDateTime(2024,2,29);\nconst xs = [Temporal.Now.plainDateISO(),Temporal.PlainTime.from('13:14'),];\nfor (const value of xs) {\n Object.defineProperty(value,'calendar',{get(){throw new Test262Error('should not get calendar property')}});\n Object.defineProperty(value,'timeZone',{get(){throw new Test262Error('should not get timeZone property')}});\n assert.throws(TypeError,()=>dt.with(value),'throws with temporal object');\n}x();" = false := by kernel_rfl

end JsProof.Test262.TemporalPartialAccess.Examples

#print axioms JsProof.Test262.TemporalPartialAccess.Outside.extend
#print axioms JsProof.Test262.TemporalPartialAccess.Outside.before
#print axioms JsProof.Test262.TemporalPartialAccess.Outside.keep
#print axioms JsProof.Test262.TemporalPartialAccess.replaced
#print axioms JsProof.Test262.TemporalPartialAccess.configure
#print axioms JsProof.Test262.TemporalPartialAccess.define
#print axioms JsProof.Test262.TemporalPartialAccess.Changed.reject
#print axioms JsProof.Test262.TemporalPartialAccess.Live.more
#print axioms JsProof.Test262.TemporalPartialAccess.initial
#print axioms JsProof.Test262.TemporalPartialAccess.invoke
#print axioms JsProof.Test262.TemporalPartialAccess.EligibleList.more
#print axioms JsProof.Test262.TemporalPartialAccess.EligibleList.tail
#print axioms JsProof.Test262.TemporalPartialAccess.missing
#print axioms JsProof.Test262.TemporalPartialAccess.EligibleList.cons
#print axioms JsProof.Test262.TemporalPartialAccess.gather
#print axioms JsProof.Test262.TemporalPartialAccess.store
#print axioms JsProof.Test262.TemporalPartialAccess.Dense.length
#print axioms JsProof.Test262.TemporalPartialAccess.Dense.head
#print axioms JsProof.Test262.TemporalPartialAccess.Dense.next
#print axioms JsProof.Test262.TemporalPartialAccess.walk
#print axioms JsProof.Test262.TemporalPartialAccess.verified
#print axioms JsProof.Test262.TemporalPartialAccess.realized

#print axioms JsProof.Test262.TemporalPartialAccess.prove
