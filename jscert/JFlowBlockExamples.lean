import JFlowObligations
import Test262Reflexivity

/-!
An inner shadow is discarded but its update of the enclosing local
reaches the next statement. A return or a write failure instead
crosses the block boundary without entering the continuation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.BlockExamples
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function nested(x) {\n" ++
  "  let y = x;\n" ++
  "  {\n" ++
  "    let z = 2n;\n" ++
  "    y += z;\n" ++
  "    {\n" ++
  "      let y = z;\n" ++
  "      y += 3n;\n" ++
  "      z = y;\n" ++
  "    }\n" ++
  "    y += z;\n" ++
  "  }\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function early(x) {\n" ++
  "  let y = 1n;\n" ++
  "  if (x) {\n" ++
  "    y += x;\n" ++
  "    if (x < 0n) return y;\n" ++
  "    y *= 2n;\n" ++
  "  }\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function fail(x) {\n" ++
  "  let y = x;\n" ++
  "  {\n" ++
  "    const y = x;\n" ++
  "    y += 1n;\n" ++
  "  }\n" ++
  "  return y;\n" ++
  "}\n" ++
  "\n" ++
  "export function signed(x) {\n" ++
  "  if (x < 0n) {\n" ++
  "    x = -x;\n" ++
  "  } else {\n" ++
  "    x++;\n" ++
  "  }\n" ++
  "  return x;\n" ++
  "}\n"

theorem supported : accepts 12 (declarations src) = true := by kernel_rfl

theorem checked : ModuleResult src (declarations src) (specs (collection supported)) :=
  Assembly.automatic supported

theorem nested (x : Int) (s : World) (r : Val) (extra : List Val) :
    Runs (system (declarations src)) (.send (.invoke 1 r (big x :: extra))) s (.ok (big (x + 7))) s := by
  apply Assembly.execution (i := 0) (vs := [big x]) (input := fun _ => x) supported _ s r extra
  change some ([big x],(.ok (big (x + 2 + 5)) : Reply)) = some ([big x],.ok (big (x + 7)))
  rw [Int.add_assoc]; rfl

def route (x : Int) (negative : Bool) : Integers.Answer :=
  let initial := Frames.put "y" 1 (fun _ => x)
  let afterAdd := Frames.put "y" (1+x) initial
  let selected : Pieces.Outcome := if negative then .error (.ok (1+x)) else .ok []
  let rest := Pieces.along selected afterAdd (fun f => .ok [("y",f "y" * 2)])
  Pieces.boundary (rest.map ([("y",1+x)] ++ ·)) initial (fun f => .ok (f "y"))

def early (x : Int) := if x = 0 then 1 else if x < 0 then 1+x else (1+x)*2

theorem continued (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 2 r [big x])) s (.ok (big (early x))) s := by
  apply Assembly.execution (i := 1) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],Exponent.result
    (if Flow.truth (big x) then route x (decide (x < 0)) else .ok 1)) =
    some ([big x],.ok (big (early x)))
  by_cases zero : x = 0
  · subst x; rfl
  · have yes : Flow.truth (big x) = true := (Comma.truth (big x)).trans (decide_eq_true zero)
    rw [yes,ite_eq_left rfl,early,ite_eq_right zero]
    by_cases negative : x < 0
    · rw [decide_eq_true negative,ite_eq_left negative]; rfl
    · rw [decide_eq_false negative,ite_eq_right negative]; rfl

theorem failed (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 3 r [big x])) s (.error .typeError) s :=
  Assembly.execution (i := 2) (vs := [big x]) (input := fun _ => x) supported rfl s r []

def signed (x : Int) := if x < 0 then -x else x + 1

theorem adjusted (x : Int) (s : World) (r : Val) :
    Runs (system (declarations src)) (.send (.invoke 4 r [big x])) s (.ok (big (signed x))) s := by
  apply Assembly.execution (i := 3) (vs := [big x]) (input := fun _ => x) supported _ s r []
  change some ([big x],Exponent.result (if decide (x < 0) then .ok (-x) else .ok (x+1))) =
    some ([big x],.ok (big (signed x)))
  by_cases lt : x < 0
  · rw [decide_eq_true lt,signed,ite_eq_left lt]; rfl
  · rw [decide_eq_false lt,signed,ite_eq_right lt]; rfl

theorem reserved : accepts 8 (declarations
    "function g(x) { { x++; let x = 2n; } return x; }") = false := by kernel_rfl

end JsProof.JSCert.FlowBridge.BlockExamples
