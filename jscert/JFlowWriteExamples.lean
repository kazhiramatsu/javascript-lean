import JFlowObligations
import Test262Reflexivity

/-!
A parameter, mutable locals, a shadowing block and a rejected write.
An abrupt right operand takes precedence over the const error.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.WriteExamples
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function local(x) {\n" ++
  "  let y = x;\n" ++
  "  y = twice(y);\n" ++
  "  if (x < 0n) y = -y;\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function rejected(x) {\n" ++
  "  const y = 0n;\n" ++
  "  y = 12n / x;\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function inner(x) {\n" ++
  "  const y = x;\n" ++
  "  if (x) {\n" ++
  "    let y = 1n;\n" ++
  "    y = y + x;\n" ++
  "    return y;\n" ++
  "  }\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "function twice(x) {\n" ++
  "  x = x * 2n;\n" ++
  "  return x;\n" ++
  "}\n"

theorem supported : accepts 9 (declarations src) = true := by kernel_rfl

theorem checked : ModuleResult src (declarations src) (specs (collection supported)) :=
  Assembly.automatic supported

def twiceAbs (x : Int) : Int := if x < 0 then -(x * 2) else x * 2

theorem mutable (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 1 r (big x :: extra)))
      s (.ok (big (twiceAbs x))) s := by
  apply Assembly.execution (i := 0) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  change some ([big x],Exponent.result (if decide (x < 0) then .ok (-(x * 2)) else .ok (x * 2))) =
    some ([big x],.ok (big (twiceAbs x)))
  by_cases lt : x < 0
  · rw [decide_eq_true lt,twiceAbs,ite_eq_left lt]; rfl
  · rw [decide_eq_false lt,twiceAbs,ite_eq_right lt]; rfl

def error (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .error .typeError

theorem rejected (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 2 r [big x])) s (error x) s := by
  apply Assembly.execution (i := 1) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],Exponent.result (Pieces.boundary
    (Writes.commit false "y" (Integers.calculate 12 x .div)) (Frames.put "y" 0 (fun _ => x))
    (fun f => .ok (f "y")))) = some ([big x],error x)
  rw [Integers.calculate,error]
  split <;> rfl

theorem shadow (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 3 r [big x]))
      s (.ok (big (if Flow.truth (big x) then 1 + x else x))) s := by
  apply Assembly.execution (i := 2) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],Exponent.result (if Flow.truth (big x) then .ok (1 + x) else .ok x)) =
    some ([big x],.ok (big (if Flow.truth (big x) then 1 + x else x)))
  split <;> rfl

theorem parameter (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 4 r [big x])) s (.ok (big (x * 2))) s :=
  Assembly.execution (i := 3) (vs := [big x]) (input := fun _ => x) supported rfl s r []

end JsProof.JSCert.FlowBridge.WriteExamples
