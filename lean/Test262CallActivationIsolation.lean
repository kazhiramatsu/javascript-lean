import Test262CallActivationChecks

/-!
Sequence and recursion allocate fresh activation-local var bindings on every call. A second tick in the old frame would return one. A fresh call sees undefined. The recursive case carries an exact lower and upper bound on call depth for arbitrary initial inputs taking the recursive branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

def tick (f : Frame) : Option Frame := do
  let old ← f.get "x"
  pure (f.assign "x" (if GeneratorMeta.strict old .undef then num 0 else num 1))

def simple (strict : Bool) := declareVar (openFrame strict [] []) "x"
def nested (strict : Bool) (arg : V) := declareVar (openFrame strict ["a"] [arg]) "x"

theorem first {f : Frame} (initial : f.get "x" = some .undef) :
    tick f = some (f.assign "x" (num 0)) ∧ (f.assign "x" (num 0)).get "x" = some (num 0) := by
  rw [tick,initial]
  exact ⟨rfl,FunctionReturn.local_first ..⟩

theorem independent (strict : Bool) :
    let old := (simple strict).assign "x" (num 0)
    tick old = some (old.assign "x" (num 1)) ∧
    tick (simple strict) = some old ∧
    old.get "x" = some (num 0) ∧
    (nested strict (num 1)).get "x" = some .undef := ⟨rfl,rfl,rfl,rfl⟩

structure Trace where
  assignment : V
  frames : List Frame

def sequence (strict : Bool) : Option Trace := do
  let a ← tick (simple strict)
  let _ ← a.get "x"
  let b ← tick (simple strict)
  let y ← b.get "x"
  pure ⟨y,[a,b]⟩

def recur (strict : Bool) : Nat → V → Option Trace
  | 0,_ => none
  | fuel+1,arg => do
    let f := nested strict arg
    if GeneratorMeta.strict (← f.get "a") (num 1) then
      pure ⟨← f.get "x",[f]⟩
    else
      let outer ← tick f
      let inner ← recur strict fuel (num 1)
      pure ⟨inner.assignment,outer :: inner.frames⟩

def parentFrame (strict : Bool) (arg : V) := (nested strict arg).assign "x" (num 0)

theorem recurse (strict : Bool) (arg : V) (step : GeneratorMeta.strict arg (num 1) = false)
    (n : Nat) :
    recur strict 1 arg = none ∧
    recur strict (n+2) arg =
      some ⟨.undef,[parentFrame strict arg,nested strict (num 1)]⟩ ∧
    (parentFrame strict arg).get "x" = some (num 0) ∧
    (nested strict (num 1)).get "x" = some .undef := by
  have get : (nested strict arg).get "a" = some arg := rfl
  rw [recur.eq_2,recur.eq_2]
  dsimp only
  rw [get]
  dsimp only [Bind.bind,Option.bind]
  rw [step]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem consecutive (strict : Bool) :
    let f := (simple strict).assign "x" (num 0)
    sequence strict = some ⟨num 0,[f,f]⟩ ∧
    f.get "x" = some (num 0) ∧ (simple strict).get "x" = some .undef :=
  ⟨rfl,rfl,rfl⟩

inductive Scenario where
  | consecutive | recursive | unbound
  deriving Lean.ToExpr, DecidableEq

def Scenario.trace (strict : Bool) : Scenario → Option Trace
  | .consecutive => sequence strict
  | .recursive => recur strict 2 (num 0)
  | .unbound => do
    let (.normal x,_) ← ThisForward.dispatch strict FunctionThis.initial .undef .plain | none
    some ⟨x,[]⟩

def Scenario.desired : Scenario → V
  | .consecutive => num 0
  | .recursive | .unbound => .undef

def Scenario.result (strict : Bool) : Scenario → Trace
  | .consecutive =>
    let f := (simple strict).assign "x" (num 0)
    ⟨num 0,[f,f]⟩
  | .recursive => ⟨.undef,[parentFrame strict (num 0),nested strict (num 1)]⟩
  | .unbound => ⟨ThisNest.bare strict,[]⟩

theorem execution (strict : Bool) (scenario : Scenario) :
    scenario.trace strict = some (scenario.result strict) := by
  cases scenario with
  | consecutive => exact (consecutive strict).1
  | recursive => exact (recurse strict (num 0) rfl 0).2.1
  | unbound => rw [Scenario.trace,(ThisNest.entered ..).1]; rfl

theorem same (strict : Bool) (scenario : Scenario) :
    GeneratorMeta.strict (scenario.result strict).assignment scenario.desired = true ↔
      scenario = .unbound → strict = true := by
  cases scenario <;> cases strict <;> decide

end JsProof.Test262.CallActivation
