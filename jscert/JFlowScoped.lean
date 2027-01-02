import JFlowObligations
import Test262Reflexivity

/-!
Local declarations and helper calls. Even a discarded initializer
can change the observable exception. The proof for the affine result
covers all input sizes and every caller state.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.Scoped
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function affine(x) {\n" ++
  "  const y = twice(x);\n" ++
  "  let z = y + 3n;\n" ++
  "  return twice(z);\n" ++
  "}\n" ++
  "\n" ++
  "export function fail(x) {\n" ++
  "  const unused = 12n / x;\n" ++
  "  return +x;\n" ++
  "}\n" ++
  "\n" ++
  "function twice(x) {\n" ++
  "  return 2n * x;\n" ++
  "}\n"

theorem supported : accepts 5 (declarations src) = true := by kernel_rfl

theorem checked : ModuleResult src (declarations src) (specs (collection supported)) :=
  Assembly.automatic supported

theorem affine (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 1 r (big x :: extra)))
      s (.ok (big (2 * (2 * x + 3)))) s :=
  Assembly.execution (i := 0) (vs := [big x]) (input := fun _ => x) supported rfl s r extra

def error (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .error .typeError

theorem failed (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 2 r [big x])) s (error x) s := by
  apply Assembly.execution (i := 1) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],Exponent.result (Integers.step (Integers.calculate 12 x .div)
    (fun _ => Integers.signed .positive x))) = some ([big x],error x)
  rw [Integers.calculate,error]
  split <;> rfl

theorem shadowed : accepts 4 (declarations
    "function g(x) {return x;} function f(x) {const g = x; return g(x);}") = false := by kernel_rfl

theorem temporal : accepts 4 (declarations
    "function f(x) {const a = b; const b = x; return a;}") = false := by kernel_rfl

end JsProof.JSCert.FlowBridge.Scoped
