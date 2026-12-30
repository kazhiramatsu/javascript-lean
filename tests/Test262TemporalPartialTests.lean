import Test262TemporalPartial
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalPartial.Examples
open Objects.Temporal Partial

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with(\"\"));" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with({year:2019,calendar:'gregory'}));assert.throws(TypeError,()=>x.with({}));" = true := by kernel_rfl
example : accepts "const z=new Temporal.ZonedDateTime(12n,\"UTC\");assert.throws(TypeError,()=>z.with(z));" = true := by kernel_rfl
example : accepts "const z=new Temporal.ZonedDateTime(12n,\"UTC\");assert.throws(TypeError,()=>z.with(new Temporal.PlainTime(5,10)));" = true := by kernel_rfl
example : accepts "const y=Temporal.PlainYearMonth.from(\"2014-02\");assert.throws(TypeError,()=>y.with({months:2}));" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const tests=[[null],[true],[\"\"],[42n,\"a\"],[Symbol(),\"b\"],[[],\"c\"],[{weeks:7},\"d\"],];for(const [value,message=String(value)] of tests){assert.throws(TypeError,()=>x.with(value),message);}" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const tests=[[Temporal.PlainDateTime.from(\"2014-10-22T14:22\"),\"other\"],[Temporal.ZonedDateTime.from(\"2017-03-04T03:04Z[UTC]\"),\"z\"]];for(const [value,message=String(value)] of tests){assert.throws(TypeError,()=>x.with(value),message);}" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const tests=[[Temporal.PlainMonthDay.from(\"2014-02-01\"),\"md\"],[Temporal.PlainYearMonth.from(\"2014-02-01\"),\"ym\"]];for(const [value,message=String(value)] of tests){assert.throws(TypeError,()=>x.with(value),message);}" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const args=[null,65n,Symbol(),true,\"ok\"];for(const argument of args){assert.throws(TypeError,()=>x.with(argument),`Does not support ${typeof argument}`);}" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const baddies=[\"-1\",\"ok\"];baddies.forEach((bad)=>{assert.throws(TypeError,()=>x.with(bad),`bad argument (${bad})`);});" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with(undefined));const strings=[\"1\",\"7\"];for(const s of strings){assert.throws(TypeError,()=>x.with(s),s);}" = true := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with({day:14}));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with({monthCode:'M11'}));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with({year:9,year:12,calendar:0}));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with(new Temporal.Instant(0n)));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with(new Temporal.Duration()));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with(new Temporal.PlainDate(2019,2,29)));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>other.with(x));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()\n=>x.with(0));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(RangeError,()=>x.with(x));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with(x));sideEffect();" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const tests=[[{}]];for(const [value,message=String(value)] of tests){assert.throws(TypeError,()=>x.with(value),message);}" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const tests=[[{day:2},\"ok\"]];for(const [value,message=String(value)] of tests){assert.throws(TypeError,()=>x.with(value),message);}" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const tests=[[undefined]];for(const [value,message=String(other)] of tests){assert.throws(TypeError,()=>x.with(value),message);}" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const baddies=[\"-1\",\"ok\"];baddies.forEach((bad)=>{assert.throws(TypeError,()=>x.with(bad),`bad argument (${bad1})`);});" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const args=[null,65n,Symbol(),true,\"ok\"];for(const argument of args){assert.throws(TypeError,()=>x.with(argument),`Does not support ${argument}`);}" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);const args=[null,65n,Symbol(),true,\"ok\"];for(const argument of args2){assert.throws(TypeError,()=>x.with(argument),`Does not support ${typeof argument}`);}" = false := by kernel_rfl
example : accepts "const String=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>String.with(1));" = false := by kernel_rfl
example : accepts "const x=new Temporal.PlainDate(2004,2,29);assert.throws(TypeError,()=>x.with({timeZone:read()}));" = false := by kernel_rfl

end JsProof.Test262.TemporalPartial.Examples

#print axioms JsProof.Objects.Temporal.Partial.branded
#print axioms JsProof.Objects.Temporal.Partial.primitive
#print axioms JsProof.Objects.Temporal.Partial.symbol
#print axioms JsProof.Objects.Temporal.Partial.undef
#print axioms JsProof.Objects.Temporal.Partial.noSlot
#print axioms JsProof.Objects.Temporal.Partial.skip
#print axioms JsProof.Objects.Temporal.Partial.decline
#print axioms JsProof.Objects.Temporal.Partial.propagate
#print axioms JsProof.Objects.Temporal.Partial.first
#print axioms JsProof.Objects.Temporal.Partial.second
#print axioms JsProof.Objects.Temporal.Partial.clear
#print axioms JsProof.Objects.Temporal.Partial.calendar_throws
#print axioms JsProof.Objects.Temporal.Partial.zone_throws
#print axioms JsProof.Test262.TemporalPartial.fields
#print axioms JsProof.Test262.TemporalPartial.unset
#print axioms JsProof.Test262.TemporalPartial.present
#print axioms JsProof.Test262.TemporalPartial.refused
#print axioms JsProof.Test262.TemporalPartial.branded
#print axioms JsProof.Test262.TemporalPartial.Home.more
#print axioms JsProof.Test262.TemporalPartial.Initial.registered
#print axioms JsProof.Test262.TemporalPartial.Initial.live
#print axioms JsProof.Test262.TemporalPartial.origin
#print axioms JsProof.Test262.TemporalPartial.called
#print axioms JsProof.Test262.TemporalPartial.construct
#print axioms JsProof.Test262.TemporalPartial.arrayFields
#print axioms JsProof.Test262.TemporalPartial.Evidence.more
#print axioms JsProof.Test262.TemporalPartial.Evidence.reject
#print axioms JsProof.Test262.TemporalPartial.evaluate
#print axioms JsProof.Test262.TemporalPartial.visible
#print axioms JsProof.Test262.TemporalPartial.prepare
#print axioms JsProof.Test262.TemporalPartial.wrap
#print axioms JsProof.Test262.TemporalPartial.Item.more
#print axioms JsProof.Test262.TemporalPartial.Items.more
#print axioms JsProof.Test262.TemporalPartial.build
#print axioms JsProof.Test262.TemporalPartial.call
#print axioms JsProof.Test262.TemporalPartial.member
#print axioms JsProof.Test262.TemporalPartial.direct
#print axioms JsProof.Test262.TemporalPartial.obtainRow
#print axioms JsProof.Test262.TemporalPartial.visit
#print axioms JsProof.Test262.TemporalPartial.tail
#print axioms JsProof.Test262.TemporalPartial.verified
#print axioms JsProof.Test262.TemporalPartial.realized

#print axioms JsProof.Test262.TemporalPartial.prove
