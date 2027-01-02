import JFlowObligations
import Test262Reflexivity

/-!
Ordered writes in expressions. No concrete argument, caller, receiver
or initial heap is fixed by these examples.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.ActionExamples
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function steps(x) {\n" ++
  "  return x++ + ++x;\n" ++
  "}\n" ++
  "\n" ++
  "export function compound(x) {\n" ++
  "  return (x += (x = 5n)) + x;\n" ++
  "}\n" ++
  "\n" ++
  "export function order(x) {\n" ++
  "  return subtract(x++, ++x);\n" ++
  "}\n" ++
  "\n" ++
  "export function saved(x) {\n" ++
  "  const prior = x++;\n" ++
  "  {\n" ++
  "    const prior = ++x;\n" ++
  "    x += prior;\n" ++
  "  }\n" ++
  "  return x - prior;\n" ++
  "}\n" ++
  "\n" ++
  "export function branch(x) {\n" ++
  "  if (x++ < 0n) return x;\n" ++
  "  return --x;\n" ++
  "}\n" ++
  "\n" ++
  "export function locked(x) {\n" ++
  "  const y = 0n;\n" ++
  "  return y = 5n / x;\n" ++
  "}\n" ++
  "\n" ++
  "function subtract(a, b) {\n" ++
  "  return a - b;\n" ++
  "}\n"

theorem supported : accepts 14 (declarations src) = true := by kernel_rfl

theorem checked : ModuleResult src (declarations src) (specs (collection supported)) :=
  Assembly.automatic supported

theorem steps (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 1 r (big x :: extra))) s
      (.ok (big (x + (x + 1 + 1)))) s := by
  apply Assembly.execution (i := 0) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  rfl

theorem compound (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 2 r (big x :: extra))) s
      (.ok (big (x + 5 + (x + 5)))) s := by
  apply Assembly.execution (i := 1) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  rfl

theorem order (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 3 r (big x :: extra))) s
      (.ok (big (x - (x + 1 + 1)))) s := by
  apply Assembly.execution (i := 2) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  rfl

theorem saved (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 4 r (big x :: extra))) s
      (.ok (big ((x + 1 + 1) + (x + 1 + 1) - x))) s := by
  apply Assembly.execution (i := 3) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  rfl

theorem ordered_difference (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 3 r (big x :: extra))) s
      (.ok (big (-2))) s := by
  have same : x - (x + 1 + 1) = -2 := by
    rw [← Int.sub_sub, ← Int.sub_sub, Int.sub_self]; rfl
  have run := order x s r extra
  rw [same] at run
  exact run

theorem branch (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 5 r (big x :: extra))) s
      (.ok (big (if x < 0 then x + 1 else x + 1 - 1))) s := by
  apply Assembly.execution (i := 4) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  change some ([big x],Exponent.result (if decide (x < 0) then .ok (x+1) else .ok (x+1-1))) = _
  by_cases neg : x < 0
  · rw [decide_eq_true neg,ite_eq_left neg];rfl
  · rw [decide_eq_false neg,ite_eq_right neg];rfl

theorem locked (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 6 r (big x :: extra))) s
      (if x = 0 then .error .rangeError else .error .typeError) s := by
  apply Assembly.execution (i := 5) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  change some ([big x],Exponent.result
    (((Effects.Record.mk (Integers.calculate 5 x .div) []).next
      (fun _ => Effects.Record.mk (.error .typeError) [])).result)) = _
  rw [Integers.calculate]
  split <;> rfl

end JsProof.JSCert.FlowBridge.ActionExamples
