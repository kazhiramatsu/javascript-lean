import JFlowObligations
import Test262Reflexivity

/-!
Compound assignment, discarded postfix and prefix values, failing
constant targets and a division whose result is unused.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.UpdateExamples
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function edit(x) {\n" ++
  "  let y = x;\n" ++
  "  y += 3n;\n" ++
  "  y++;\n" ++
  "  --y;\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function rejected(x) {\n" ++
  "  const y = x;\n" ++
  "  y /= 0n;\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function locked(x) {\n" ++
  "  const y = x;\n" ++
  "  ++y;\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function discarded(x) {\n" ++
  "  12n / x;\n" ++
  "  return 5n;\n" ++
  "}\n"

theorem supported : accepts 7 (declarations src) = true := by kernel_rfl

theorem checked : ModuleResult src (declarations src) (specs (collection supported)) :=
  Assembly.automatic supported

theorem edit (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 1 r [big x])) s (.ok (big (x + 3))) s := by
  apply Assembly.execution (i := 0) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],(.ok (big (x + 3 + 1 - 1)) : Reply)) = some ([big x],.ok (big (x + 3)))
  rw [Int.add_sub_cancel]

theorem rejected (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 2 r [big x])) s (.error .rangeError) s :=
  Assembly.execution (i := 1) (vs := [big x]) (input := fun _ => x) supported rfl s r []

theorem locked (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 3 r [big x])) s (.error .typeError) s :=
  Assembly.execution (i := 2) (vs := [big x]) (input := fun _ => x) supported rfl s r []

def finish (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .ok (big 5)

theorem discarded (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 4 r [big x])) s (finish x) s := by
  apply Assembly.execution (i := 3) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],Exponent.result (Pieces.boundary
    (ExpressionStmt.completion (Condition.use (Integers.calculate 12 x .div) (fun v => .ok (big v))))
    (fun _ => x) (fun _ => .ok 5))) =
    some ([big x],finish x)
  rw [finish,Integers.calculate]
  split <;> rfl

end JsProof.JSCert.FlowBridge.UpdateExamples
