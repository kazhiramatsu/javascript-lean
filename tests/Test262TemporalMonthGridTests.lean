import Test262TemporalMonthGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalMonthGrid.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate}`);}" = true := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],[Temporal.PlainDate.from('2000-02-05'),29],]; for(const [plainDate, expected] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = true := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = true := by kernel_rfl
example : accepts "const tests=[[2024,4,12,9,42,15,30]];for(const [year,month,day,hour,minute,second,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(year,month,day,hour,minute,second,3,4,5);assert.sameValue(plainDateTime.daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = true := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainYearMonth(2100,2),28],[Temporal.PlainYearMonth.from('2000-02'),29],]; for(const [plainYearMonth, expected] of tests){assert.sameValue(plainYearMonth.daysInMonth,expected,`${expected} days in the month of ${plainYearMonth}`);}" = true := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDateTime(2017,8,18),]; for(const plainDateTime of tests){assert.sameValue(plainDateTime.daysInWeek,7,`Seven days in the week of ${plainDateTime}`);}" = true := by kernel_rfl
example : accepts "const tests = [new Temporal.ZonedDateTime(26646277281234n,\"UTC\"),]; for(const zonedDateTime of tests){assert.sameValue(zonedDateTime.daysInWeek,7,`Seven days in the week of ${zonedDateTime}`);}" = true := by kernel_rfl
example : accepts "const tests=[[2001,4,16,30],[2001,5,16,31]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = true := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],\n// inner arrays\n[Temporal.PlainDate.from('2000-02-05'),29],]; for(const [plainDate, expected] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = true := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,5,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(-271823,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,2,31),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),new Temporal.PlainDateTime(2017,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const plainDate of wrong){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInMonth,7,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,7,`Five days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const plainDate of tests){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate.toString()}`);}" = false := by kernel_rfl
example : accepts "const tests = [new Temporal.PlainDate(2017,8,18),]; for(const x of tests){assert.sameValue(plainDate.daysInWeek,7,`Seven days in the week of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),29],[Temporal.PlainDate.from('2000-02-05'),29],]; for(const [plainDate, expected] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],[Temporal.PlainDate.from('2000-02-05'),28],]; for(const [plainDate, expected] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],[Temporal.PlainDate.from('1900-02-05'),29],]; for(const [plainDate, expected] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],[Temporal.PlainDate.from('2000-13-05'),29],]; for(const [plainDate, expected] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],[Temporal.PlainDate.from('2000-02-05'),29],]; for(const [plainDate, plainDate] of tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainDate(2100,2,1),28],[Temporal.PlainDate.from('2000-02-05'),29],]; for(const [plainDate, expected] in tests){assert.sameValue(plainDate.daysInMonth,expected,`${expected} days in the month of ${plainDate}`);}" = false := by kernel_rfl
example : accepts "const tests = [[new Temporal.PlainYearMonth(2100,2),28,28],[Temporal.PlainYearMonth.from('2000-02'),29],]; for(const [plainYearMonth, expected] of tests){assert.sameValue(plainYearMonth.daysInMonth,expected,`${expected} days in the month of ${plainYearMonth}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"-02:00\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,29]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29,0]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,d,m,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29]];for(const [m,d,y,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,28]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${expected}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,2,12,29]];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,26,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,4,12,9,42,15,30]];for(const [year,month,day,hour,minute,second,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(year,month,day,minute,hour,second,3,4,5);assert.sameValue(plainDateTime.daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "var tests=[[2024,4,12,9,42,15,30]];for(const [year,month,day,hour,minute,second,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(year,month,day,hour,minute,second,3,4,5);assert.sameValue(plainDateTime.daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl
example : accepts "const tests=[[2024,4,12,9,42,15,30]];for(const [year,month,day,hour,minute,second,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(year,month,day,hour,minute,second,3,4,5);assert.sameValue(plainDateTime.daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}print()" = false := by kernel_rfl
example : accepts "const tests=[];for(const [y,m,d,expected] of tests){const plainDateTime=new Temporal.PlainDateTime(y,m,d,9,42,15,3,4,5);assert.sameValue(plainDateTime.toZonedDateTime(\"UTC\").daysInMonth,expected,`${expected} days in the month of ${plainDateTime}`);}" = false := by kernel_rfl

end JsProof.Test262.TemporalMonthGrid.Examples



#print axioms JsProof.Test262.TemporalMonthGrid.valid
#print axioms JsProof.Test262.TemporalMonthGrid.Valid.direct
#print axioms JsProof.Test262.TemporalMonthGrid.savedLater
#print axioms JsProof.Test262.TemporalMonthGrid.prepare
#print axioms JsProof.Test262.TemporalMonthGrid.entry
#print axioms JsProof.Test262.TemporalMonthGrid.Ready.keep
#print axioms JsProof.Test262.TemporalMonthGrid.build
#print axioms JsProof.Test262.TemporalMonthGrid.destructure
#print axioms JsProof.Test262.TemporalMonthGrid.unpack
#print axioms JsProof.Test262.TemporalMonthGrid.sameOrigin
#print axioms JsProof.Test262.TemporalMonthGrid.select
#print axioms JsProof.Test262.TemporalMonthGrid.arguments
#print axioms JsProof.Test262.TemporalMonthGrid.linked
#print axioms JsProof.Test262.TemporalMonthGrid.step
#print axioms JsProof.Test262.TemporalMonthGrid.loop
#print axioms JsProof.Test262.TemporalMonthGrid.runs
#print axioms JsProof.Test262.TemporalMonthGrid.verified
#print axioms JsProof.Test262.TemporalMonthGrid.prove
