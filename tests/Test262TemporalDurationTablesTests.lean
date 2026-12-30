import Test262TemporalDurationTables
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationTables.Examples
open Objects.Temporal

def firstDay : Date := ⟨-271821,4,19⟩
def edge : Date := ⟨-271821,4,20⟩

theorem first_date : Add.compute (.date edge) true {days := 1} =
    some (.date firstDay) := by kernel_rfl
theorem date_direction : Add.compute (.date firstDay) false {hours := 25} =
    some (.date edge) := by kernel_rfl
theorem before_date : Add.compute (.date firstDay) true {days := 1} =
    none := by kernel_rfl
theorem excluded_midnight : Add.compute (.dateTime edge {}) true {days := 1} =
    none := by kernel_rfl
theorem following_nanosecond :
    Add.compute (.dateTime edge {nanosecond := 1}) true {days := 1} =
      some (.dateTime firstDay {nanosecond := 1}) := by kernel_rfl

def accepts (helper : Bool) (parts : List String) :=
  ((parts.mapM read).bind assemble).any (check helper)

example : accepts false [
  "const instance = new Temporal.Instant(1n);\nconst maxCases = [",
  "  [\"PT0.000000003S\", \"case 0\"],",
  "  [{ nanoseconds:3 }, \"case 1\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  assert.sameValue(result.epochNanoseconds, -2n, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT1S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.subtract(arg);\n  assert.sameValue(result.epochNanoseconds, 1000000001n, `operation succeeds with ${descr}`);\n}"] = true := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainDate(2000,2,29);\nconst maxCases = [",
  "  [{years:1}, \"case 0\"],",
  "  [\"P1Y\", \"case 1\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDate(result, 2001,2,\"M02\",28, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT25H\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDate(result, 2000,2,\"M02\",28, `operation succeeds with ${descr}`);\n}"] = true := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainTime(3,4,5);\nconst maxCases = [",
  "  [{ years:4294967295, hours:6 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  TemporalHelpers.assertPlainTime(result, 21,4,5,0,0,0, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT1.3S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.subtract(arg);\n  TemporalHelpers.assertPlainTime(result, 3,4,6,300,0,0, `operation succeeds with ${descr}`);\n}"] = true := by kernel_rfl
example : accepts false [
  "const instance = new Temporal.ZonedDateTime(0n,\"UTC\");\nconst maxCases = [",
  "  [\"P100000000D\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  assert.sameValue(result.epochNanoseconds, 8640000000000000000000n, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [{ days:-100000000 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  assert.sameValue(result.epochNanoseconds, -8640000000000000000000n, `operation succeeds with ${descr}`);\n}"] = true := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainYearMonth(1995,3);\nconst maxCases = [",
  "  [\"P2M\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainYearMonth(result, 1995,5,\"M05\", `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-P3M\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainYearMonth(result, 1994,12,\"M12\", `operation succeeds with ${descr}`);\n}"] = true := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainDateTime(1999,12,31,23,59,59);\nconst maxCases = [",
  "  [\"PT1S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDateTime(result, 2000,1,\"M01\",1,0,0,0,0,0,0, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [{ nanoseconds:-2 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDateTime(result, 1999,12,\"M12\",31,23,59,58,999,999,998, `operation succeeds with ${descr}`);\n}"] = true := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.Instant(1n);\nconst maxCases = [",
  "  [\"PT0.000000003S\", \"case 0\"],",
  "  [{ nanoseconds:3 }, \"case 1\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  assert.sameValue(result.epochNanoseconds, -2n, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT1S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.subtract(arg);\n  assert.sameValue(result.epochNanoseconds, 1000000001n, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts false [
  "const instance = new Temporal.PlainDate(2000,2,29);\nconst maxCases = [",
  "  [{years:1}, \"case 0\"],",
  "  [\"P1Y\", \"case 1\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDate(result, 2001,2,\"M02\",28, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT25H\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDate(result, 2000,2,\"M02\",28, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainTime(3,4,5);\nconst maxCases = [",
  "  [{ years:4294967296, hours:6 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  TemporalHelpers.assertPlainTime(result, 21,4,5,0,0,0, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT1.3S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.subtract(arg);\n  TemporalHelpers.assertPlainTime(result, 3,4,6,300,0,0, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainDateTime(1999,12,31,23,59,59);\nconst maxCases = [",
  "  [\"PT1S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDateTime(result, 2000,1,\"M01\",1,0,0,0,0,0,0, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [{ nanoseconds:-2 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDateTime(result, 1999,12,\"M12\",31,23,59,58,999,999,997, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainYearMonth(1995,3);\nconst maxCases = [",
  "  [\"P2M\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainYearMonth(result, 1995,5,\"M05\", `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-P3M\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainYearMonth(result, 1994,12,\"M01\", `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts false [
  "const instance = new Temporal.Instant(1n);\nconst maxCases = [",
  "  [\"PT0.000000003S\", \"case 0\"],",
  "  [{ nanoseconds:3 }, \"case 1\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  assert.sameValue(result.epochNanoseconds, -2n, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT1S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  assert.sameValue(result.epochNanoseconds, 1000000001n, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainDate(2000,2,29);\nconst maxCases = [",
  "  [{years:1}, \"case 0\"],",
  "  [\"P2Y\", \"case 1\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDate(result, 2001,2,\"M02\",28, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [\"-PT25H\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  TemporalHelpers.assertPlainDate(result, 2000,2,\"M02\",28, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts true [
  "const instance = new Temporal.PlainTime(3,4,5);\nconst maxCases = [",
  "  [{ years:4294967295, hours:6 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.subtract(arg);\n  TemporalHelpers.assertPlainTime(result, 21,4,5,0,0,0, `operation succeeds with ${arg}`);\n}\nconst minCases = [",
  "  [\"-PT1.3S\", \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.subtract(arg);\n  TemporalHelpers.assertPlainTime(result, 3,4,6,300,0,0, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl
example : accepts false [
  "const instance = new Temporal.ZonedDateTime(0n,\"UTC\");\nconst maxCases = [",
  "  [\"P100000000D\", \"case 0\"],",
  "];\nfor (const [arg, descr] of maxCases) {\n  const result = instance.add(arg);\n  assert.sameValue(result.epochNanoseconds, 8640000000000000000000n, `operation succeeds with ${descr}`);\n}\nconst minCases = [",
  "  [{ days:-100000001 }, \"case 0\"],",
  "];\nfor (const [arg, descr] of minCases) {\n  const result = instance.add(arg);\n  assert.sameValue(result.epochNanoseconds, -8640000000000000000000n, `operation succeeds with ${descr}`);\n}"] = false := by kernel_rfl

end JsProof.Test262.TemporalDurationTables.Examples

#print axioms JsProof.Objects.Temporal.Add.anchored
#print axioms JsProof.Test262.TemporalDurationTables.Examples.first_date
#print axioms JsProof.Test262.TemporalDurationTables.Examples.date_direction
#print axioms JsProof.Test262.TemporalDurationTables.Examples.before_date
#print axioms JsProof.Test262.TemporalDurationTables.Examples.excluded_midnight
#print axioms JsProof.Test262.TemporalDurationTables.Examples.following_nanosecond
#print axioms JsProof.Test262.TemporalDurationTables.converted
#print axioms JsProof.Test262.TemporalDurationTables.advanced
#print axioms JsProof.Test262.TemporalDurationTables.Advanced.valid
#print axioms JsProof.Test262.TemporalDurationTables.Advanced.family
#print axioms JsProof.Test262.TemporalDurationTables.calendar_irrelevant
#print axioms JsProof.Test262.TemporalDurationTables.evaluated
#print axioms JsProof.Test262.TemporalDurationTables.Context.keep
#print axioms JsProof.Test262.TemporalDurationTables.possible
#print axioms JsProof.Test262.TemporalDurationTables.visit
#print axioms JsProof.Test262.TemporalDurationTables.loop
#print axioms JsProof.Test262.TemporalDurationTables.ran
#print axioms JsProof.Test262.TemporalDurationTables.verified
#print axioms JsProof.Test262.TemporalDurationTables.realized


#print axioms JsProof.Test262.TemporalDurationTables.pass
