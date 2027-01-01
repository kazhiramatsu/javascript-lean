import JFlowAnalyze
import Test262Reflexivity

/-!
The only description of the implementation is the JavaScript source.
The arithmetic theorem covers the whole file, including local helpers.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.JSCert.FlowBridge.Generated
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Analyze

def src := "export function divide(x) { return 12n / x; }\n" ++
  "function identity(x) { return ~~x; }\n" ++
  "export function together(x, y) { return (x + y) << 1n; }\n" ++
  "export function maybe(n, d) { return d && n / d; }\n" ++
  "export function impossible(x) { return +x || 1n; }\n"

theorem supported : (analyze 3 src).isSome = true := by kernel_rfl

def file := (analyze 3 src).get supported

theorem complete : ModuleResult src (program file) (specs file) := automatic supported

theorem free_name :
    analyze 3 "export function f(x) { return x + y; }" = none := by kernel_rfl

theorem missing_body :
    analyze 3 ("export function f(x) { return x; }\n" ++
      "function helper(x) { x = 2n; return x; }") = none := by kernel_rfl

theorem unsupported :
    analyze 3 "export function f(x) { return x << x; }" = none := by kernel_rfl

theorem wrong_number_domain :
    analyze 3 "export function f(x) { return x + 1; }" = none := by kernel_rfl

theorem empty : analyze 3 "" = none := by kernel_rfl

theorem shallow : analyze 2 src = none := by kernel_rfl

end JsProof.JSCert.FlowBridge.Generated
