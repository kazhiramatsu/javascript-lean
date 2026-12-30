import Test262TemporalRelations
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalRelations.Examples
open Objects.Temporal Relations

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const one=new Temporal.PlainYearMonth(2017,5,undefined,8);const two=new Temporal.PlainYearMonth(2017,5,'iso8601',9);assert.sameValue(Temporal.PlainYearMonth.compare(one,two),-1);" = true := by kernel_rfl
example : accepts "const one=new Temporal.PlainYearMonth(2017,5,undefined,8);const two=new Temporal.PlainYearMonth(2017,5,'iso8601',9);assert(!two.equals(one));" = true := by kernel_rfl
example : accepts "const jan=Temporal.PlainYearMonth.from('2023-01');assert(jan.equals('2023-01'));" = true := by kernel_rfl
example : accepts "let a=new Temporal.ZonedDateTime(203n,'UTC','iso8601');let b=new Temporal.ZonedDateTime(203n,'+00:00');assert.sameValue(Temporal.ZonedDateTime.compare(a,b),0);" = true := by kernel_rfl
example : accepts "let a=new Temporal.ZonedDateTime(203n,'UTC','iso8601');let b=new Temporal.ZonedDateTime(203n,'+00:00');assert(!a.equals(b));" = true := by kernel_rfl
example : accepts "let a=new Temporal.ZonedDateTime(203n,'+00:00','iso8601');let b=new Temporal.ZonedDateTime(203n,'+00:00');assert(a.equals(b));" = true := by kernel_rfl
example : accepts "const d=Temporal.PlainDate.from('2007-09-05');assert.sameValue(Temporal.PlainDate.compare('2007-09-06',d),1);" = true := by kernel_rfl
example : accepts "const d=Temporal.PlainDate.from('2007-09-05');assert(d.equals('2007-09-05'));" = true := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(x,y),-1)\nassert.sameValue(Temporal.Instant.compare(x,x),0)" = true := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(x,y),-1)/*\n*/assert.sameValue(Temporal.Instant.compare(x,x),0)" = true := by kernel_rfl
example : accepts "let x=Temporal.Instant.from('1966-01-01T00:00Z');let y=new Temporal.Instant(511n);assert(!y.equals(x));" = true := by kernel_rfl
example : accepts "const t=Temporal.PlainTime.from('12:01:03.002');assert.sameValue(Temporal.PlainTime.compare(t,'12:01:03.002000001'),-1);" = true := by kernel_rfl
example : accepts "const t=Temporal.PlainTime.from('12:01:03.002');assert.sameValue(t.equals('12:01:03.002'),true,'exact');" = true := by kernel_rfl
example : accepts "assert.sameValue(Temporal.PlainDateTime.compare(new Temporal.PlainDateTime(2020,7,1,14,1,2,8,31,1),new Temporal.PlainDateTime(2020,7,1,14,1,2,8,31,2)),-1);" = true := by kernel_rfl
example : accepts "assert.sameValue(Temporal.PlainDateTime.compare(new Temporal.PlainDateTime(2020,7,1,14,1,2,8,31,55),new Temporal.PlainDateTime(2020,7,2,14,1,2,8,31,0)),-1);" = true := by kernel_rfl
example : accepts "assert.sameValue(Temporal.Instant.compare(new Temporal.Instant(8_251n),new Temporal.Instant(0n)),1);" = true := by kernel_rfl
example : accepts "assert.sameValue(Temporal.PlainTime.compare(new Temporal.PlainTime(2),new Temporal.PlainTime(1,59,59)),1);" = true := by kernel_rfl
example : accepts "const one=new Temporal.PlainYearMonth(2017,5,undefined,8);const two=new Temporal.PlainYearMonth(2017,5,'iso8601',9);assert.sameValue(Temporal.PlainYearMonth.compare(one,two),0);" = false := by kernel_rfl
example : accepts "const one=new Temporal.PlainYearMonth(2017,5,undefined,8);const two=new Temporal.PlainYearMonth(2017,5,'iso8601',9);assert(one.equals(two));" = false := by kernel_rfl
example : accepts "let a=new Temporal.ZonedDateTime(203n,'UTC','iso8601');let b=new Temporal.ZonedDateTime(203n,'+00:00');assert.sameValue(Temporal.ZonedDateTime.compare(a,b),1);" = false := by kernel_rfl
example : accepts "let a=new Temporal.ZonedDateTime(203n,'UTC','iso8601');let b=new Temporal.ZonedDateTime(203n,'+00:00');assert(a.equals(b));" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(y,y),-0);" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(y,y),1);" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(x,unknown),0);" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert(x.equals(x));" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert(!x.equals(x));" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert('invalid'.equals(x));" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(x,y),-1) assert.sameValue(Temporal.Instant.compare(x,x),0)" = false := by kernel_rfl
example : accepts "const x=Temporal.Instant.from('1966-01-01T00:00Z');const y=new Temporal.Instant(511n);assert.sameValue(Temporal.Instant.compare(x,y),-1)\nassert.sameValue(Temporal.Instant.compare(x,x),0)\nnotAScript();" = false := by kernel_rfl
example : accepts "const d=Temporal.PlainDate.from('2007-09-05');assert(d.equals('2007-09-06'));" = false := by kernel_rfl
example : accepts "const d=Temporal.PlainDate.from('2007-09-05');assert(d.equals('2007-02-29'));" = false := by kernel_rfl
example : accepts "const d=Temporal.PlainDate.from('2007-09-05');assert.sameValue(Temporal.PlainDate.compare(d,new Temporal.PlainTime(1)),0);" = false := by kernel_rfl
example : accepts "assert.sameValue(Temporal.PlainTime.compare(new Temporal.PlainTime(25),new Temporal.PlainTime(25)),0);" = false := by kernel_rfl
example : accepts "const assert=Temporal.PlainTime.from('12:01:03.002');assert(assert.equals(assert));" = false := by kernel_rfl
example : accepts "assert.sameValue(Temporal.PlainDateTime.compare(new Temporal.PlainDateTime(2020,7,1,14,1,2,8,31,1),new Temporal.PlainDateTime(2020,7,1,14,1,2,8,31,2)),0);" = false := by kernel_rfl
example : accepts "const one=new Temporal.PlainYearMonth(2017,5,undefined,8);const two=new Temporal.PlainYearMonth(2017,5,'iso8601',9);" = false := by kernel_rfl

def joined (x y : String) : Option Program := do
  assemble [← read x,← read "",← read y]

def first := "const a=new Temporal.Instant(2n);assert(a.equals(a))"
def second := "assert(a.equals(a))"

example : (joined first second).any check = true := by kernel_rfl
example : accepts (first ++ second) = false := by kernel_rfl
example : (joined first "bad()").any check = false := by kernel_rfl
example : (joined "const broken = /*" "*/ 1;").isSome = false := by kernel_rfl

end JsProof.Test262.TemporalRelations.Examples

#print axioms JsProof.Objects.Temporal.Relations.compared
#print axioms JsProof.Objects.Temporal.Relations.Compared.result
#print axioms JsProof.Objects.Temporal.Relations.Compared.range
#print axioms JsProof.Objects.Temporal.Relations.Compared.reverse
#print axioms JsProof.Objects.Temporal.Relations.Compared.zero
#print axioms JsProof.Objects.Temporal.Relations.reversed
#print axioms JsProof.Objects.Temporal.Relations.zero_iff
#print axioms JsProof.Objects.Temporal.Relations.extractDates
#print axioms JsProof.Objects.Temporal.Relations.faithfulDate
#print axioms JsProof.Objects.Temporal.Relations.faithfulTime
#print axioms JsProof.Objects.Temporal.Relations.faithful
#print axioms JsProof.Objects.Temporal.Relations.equal_iff
#print axioms JsProof.Objects.Temporal.Relations.result
#print axioms JsProof.Objects.Temporal.Relations.sameInstant
#print axioms JsProof.Objects.Temporal.Relations.sameZoned
#print axioms JsProof.Objects.Temporal.Relations.referenceDay

#print axioms JsProof.Test262.TemporalRelations.decoded
#print axioms JsProof.Test262.TemporalRelations.fixed
#print axioms JsProof.Test262.TemporalRelations.origin
#print axioms JsProof.Test262.TemporalRelations.Home.more
#print axioms JsProof.Test262.TemporalRelations.Initial.possible
#print axioms JsProof.Test262.TemporalRelations.invoked
#print axioms JsProof.Test262.TemporalRelations.Stored.ready
#print axioms JsProof.Test262.TemporalRelations.Stored.more
#print axioms JsProof.Test262.TemporalRelations.allocate
#print axioms JsProof.Test262.TemporalRelations.Allocated.distinct
#print axioms JsProof.Test262.TemporalRelations.create
#print axioms JsProof.Test262.TemporalRelations.declare
#print axioms JsProof.Test262.TemporalRelations.Bound.read
#print axioms JsProof.Test262.TemporalRelations.Pending.start
#print axioms JsProof.Test262.TemporalRelations.Present.more
#print axioms JsProof.Test262.TemporalRelations.Present.cons
#print axioms JsProof.Test262.TemporalRelations.setup
#print axioms JsProof.Test262.TemporalRelations.Available.more
#print axioms JsProof.Test262.TemporalRelations.evaluate
#print axioms JsProof.Test262.TemporalRelations.receiver
#print axioms JsProof.Test262.TemporalRelations.convert
#print axioms JsProof.Test262.TemporalRelations.invoke
#print axioms JsProof.Test262.TemporalRelations.passed
#print axioms JsProof.Test262.TemporalRelations.run
#print axioms JsProof.Test262.TemporalRelations.runAll
#print axioms JsProof.Test262.TemporalRelations.verified
#print axioms JsProof.Test262.TemporalRelations.realized


#print axioms JsProof.Test262.TemporalRelations.prove
