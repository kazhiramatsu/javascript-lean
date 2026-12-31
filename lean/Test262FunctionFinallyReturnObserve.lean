import Test262FunctionFinallyReturnInvoke

/-! Read the current reassigned function exactly once in each observation. The assignment and call are consecutive and no function captures the mutable name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)

inductive Test where
  | returns (n : Nat)
  | caught (n : Nat)
  deriving Lean.ToExpr

structure Case where
  fn : Function
  test : Test
  deriving Lean.ToExpr

abbrev Program := List Case

def matchesTest (out : Except Datum Datum) : Test → Bool
  | .returns n => match out with
    | .ok v => decide (v = value n)
    | .error _ => false
  | .caught n => recovery n out

def Observed (out : Except Datum Datum) : Test → Prop
  | .returns n => out = .ok (value n)
  | .caught n => Caught n out

theorem observed {x t} (ok : matchesTest x t = true) : Observed x t := by
  cases t with
  | returns n =>
    cases x with
    | ok v => exact congrArg Except.ok (of_decide_eq_true ok)
    | error => cases ok
  | caught => exact recovered ok

def test (c : Case) :=
  match invoke c.fn with
  | some out => matchesTest out c.test
  | none => false

def Checked (c : Case) :=
  ∃ out, Called c.fn out ∧ Observed out c.test

theorem checked {c} (ok : test c = true) : Checked c := by
  unfold test at ok
  cases hit : invoke c.fn with
  | some out =>
    rw [hit] at ok
    exact ⟨out,called_iff.mp hit,observed ok⟩
  | none => rw [hit] at ok; cases ok

end JsProof.Test262.FunctionFinallyReturn
