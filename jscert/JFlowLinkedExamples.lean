import JFlowAssembly
import Test262Reflexivity

/-!
Direct calls with forward references, repeated helpers and nested
failures. A cycle, a shadowing parameter and a missing positional
argument each prevent automatic certification.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.LinkedExamples
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function quotient(x) { return twice(divide(x)) + 1n; }\n" ++
  "export function guard(x) { return x && quotient(x); }\n" ++
  "export function unused(x) { return first(x, divide(0n)); }\n" ++
  "export function order(x) { return first(+x, divide(0n)); }\n" ++
  "function first(x) { return x; }\n" ++
  "function twice(x) { return x << 1n; }\n" ++
  "function divide(d) { return 12n / d; }\n"

theorem supported : accepts 6 (declarations src) = true := by kernel_rfl

def file := collection supported

theorem all : ModuleResult src (declarations src) (specs file) :=
  Assembly.automatic supported

theorem cycle : accepts 6 (declarations
    "function a(x) { return b(x); } function b(x) { return a(x); }") = false := by kernel_rfl

theorem shadow : accepts 6 (declarations
    "function f(x) { return x; } function g(f) { return f(2n); }") = false := by kernel_rfl

theorem too_few : accepts 6 (declarations
    "function f(x) { return x; } function g() { return f(); }") = false := by kernel_rfl

theorem unknown_helper : accepts 6 (declarations
    "function f(x) { return external(x); }") = false := by kernel_rfl

def answer (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .ok (big (Int.tdiv 12 x * 2 + 1))

def Calls (address : Nat) (x : Int) (result : Reply) :=
  ∀ s receiver extra, Runs (system (declarations src))
    (.send (.invoke address receiver (big x :: extra))) s result s

theorem quotient (x : Int) : Calls 1 x (answer x) := by
  apply Assembly.execution (i := 0) (input := fun _ => x) (vs := [big x]) supported
  change some ([big x],Exponent.result
    (Integers.step (Integers.step (Integers.calculate 12 x .div) (fun z => Integers.calculate z 1 .shl))
      (fun z => Integers.calculate z 1 .add))) =
    some ([big x],answer x)
  rw [Integers.calculate,answer]
  split <;> rfl

theorem guard (x : Int) : Calls 2 x (if x = 0 then .ok (big 0) else answer x) := by
  apply Assembly.execution (i := 1) (input := fun _ => x) (vs := [big x]) supported
  change some ([big x],Exponent.result
    (if decide (x ≠ 0) = true then
      Integers.step (Integers.step (Integers.calculate 12 x .div) (fun z => Integers.calculate z 1 .shl))
        (fun z => Integers.calculate z 1 .add)
     else .ok x)) = _
  by_cases eq : x = 0
  · subst x; rfl
  · rw [ite_eq_left (decide_eq_true eq),ite_eq_right eq,Integers.calculate,answer]
    split <;> rfl

theorem zero_guard : Calls 2 0 (.ok (big 0)) :=
  Assembly.execution (i := 1) (input := fun _ => 0) (vs := [big 0]) supported rfl

theorem unused (x : Int) : Calls 3 x (.error .rangeError) :=
  Assembly.execution (i := 2) (input := fun _ => x) (vs := [big x]) supported rfl

theorem first_error (x : Int) : Calls 4 x (.error .typeError) :=
  Assembly.execution (i := 3) (input := fun _ => x) (vs := [big x]) supported rfl

end JsProof.JSCert.FlowBridge.LinkedExamples
