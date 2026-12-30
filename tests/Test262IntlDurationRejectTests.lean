import Test262Reflexivity
import Test262IntlDurationReject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationReject.Checks
open Objects Values
open Intl.Duration (Axis Input analyze fails convert Fails order)
open GeneratorMeta (num)
def minutes (n : Int) : Input := .bag [("hours",num 2),("minutes",.primitive (.number (.ofInt n)))]
example : fails (minutes 1) .rangeError = false := by kernel_rfl
example : fails (minutes (-1)) .rangeError = true := by kernel_rfl
example : fails (minutes (-1)) .typeError = false := by kernel_rfl
example : fails (.bag [("days",num 0)]) .typeError = false := by kernel_rfl
example : fails (.bag [("days",.undef)]) .typeError = true := by kernel_rfl
example : fails (.bag [("day",num 1)]) .typeError = true := by kernel_rfl
example : analyze (.scalar (.object 1)) = none := by kernel_rfl
example : analyze (.bag [("weeks",.symbol 0)]) = none := by kernel_rfl
example : (analyze (.bag [("seconds",.primitive (.number .negInfinity)),
    ("days",.primitive (.number .posInfinity))])).map Intl.Duration.Report.reads = some [.days] :=
  by kernel_rfl
example : trace .minutes = [.days,.hours,.microseconds,.milliseconds,.minutes] := by kernel_rfl

def body (arrow source : String) :=
  match lexAll ("assert.throws(RangeError,()" ++ arrow ++ "=>{df.format(" ++ source ++ "), 'x'});") with
  | .error _ => false
  | .ok ts => (Read.trial false ts).isSome
example : body " " "{hours:4,minutes:-3}" = true := by kernel_rfl
example : body "/*\n*/" "{hours:4,minutes:-3}" = false := by kernel_rfl
example : body " " "12 n" = false := by kernel_rfl
example : body " " "'P1Y'" = false := by kernel_rfl
example : body " " "-7n" = true := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationReject.passBoth
end JsProof.Test262.IntlDurationReject.Checks
