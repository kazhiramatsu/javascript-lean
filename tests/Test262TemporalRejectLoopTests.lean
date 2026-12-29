import Test262TemporalRejectLoop
import Test262Reflexivity

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalRejectLoop.Inspection
open Objects Objects.Temporal
open GeneratorMeta (ascii)

def seconds (s : String) := ISO.rejects .time (ascii s)
example : seconds "17:31.5" = true := by kernel_rfl
example : seconds "08,2" = true := by kernel_rfl
example : seconds "t19:11,6" = true := by kernel_rfl
example : seconds "0421.010" = true := by kernel_rfl
example : seconds "17:31:00.5" = false := by kernel_rfl
example : seconds "08:46:12,2" = false := by kernel_rfl
example : seconds "t191112.125" = false := by kernel_rfl
example : seconds "2016-12-31T23:59:60.125" = false := by kernel_rfl
example : seconds "11:28:03+02:00:03.05" = false := by kernel_rfl
example : seconds "2010-02-03 14.2[Europe/Paris]" = true := by kernel_rfl
example : seconds "2010-02-03T14:23:12.50[Europe/Paris]" = false := by kernel_rfl

def checkedJS (src : String) := ((lexAll src).toOption.bind parse).map accepted
def setup := "const instance=new Temporal.PlainDate(2007,3,12)"
def call := "instance.equals(arg)"
def rows (arg site : String) := "const invalidStrings=[['" ++ arg ++ "','why'],];" ++
  "for(const [arg,description] of invalidStrings){assert.throws(RangeError,()=>" ++ site ++
  ",`${description} not allowed in time string`);}"
def invalid := rows "1979-07-19T14:28.123" call
example : checkedJS (setup ++ "\n" ++ invalid) = some true := by kernel_rfl
example : checkedJS (setup ++ ";" ++ invalid) = some true := by kernel_rfl
example : checkedJS (setup ++ " " ++ invalid) = none := by kernel_rfl
example : checkedJS (setup ++ "\n" ++ rows "1979-07-19T14:28:03.123" call) =
    some false := by kernel_rfl
example : checkedJS (rows "15.5" "Temporal.PlainTime.from(arg)") = some true := by kernel_rfl
example : checkedJS (rows "15.5" "Temporal.PlainTime.from(description)") = none := by kernel_rfl
example : checkedJS (rows "15.5" "Temporal.PlainTime.compare(new Temporal.PlainTime(13),arg)") =
    some true := by kernel_rfl
example : checkedJS (rows "15.5" "Temporal.PlainTime.compare(new Temporal.Instant(0n),arg)") =
    some false := by kernel_rfl
example : checkedJS (rows "15.5" "Temporal.PlainTime.from(arg)" ++ "void 0;") = none := by kernel_rfl

end JsProof.Test262.TemporalRejectLoop.Inspection

#print axioms JsProof.Objects.Temporal.ISO.leftover
#print axioms JsProof.Objects.Temporal.ISO.misplaced_fraction
#print axioms JsProof.Test262.TemporalRejectLoop.parse
#print axioms JsProof.Test262.TemporalRejectLoop.visit
#print axioms JsProof.Test262.TemporalRejectLoop.verified
#print axioms JsProof.Test262.TemporalRejectLoop.realized
#print axioms JsProof.Test262.TemporalRejectLoop.pass
