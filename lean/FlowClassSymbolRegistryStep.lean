import FlowClassSymbolRegistryExpr
import FlowClassCommandAfter

/-! Commit the observation journal before checking the assertion. Only
    a successful assertion increments the count; binds require normal values. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.SymbolRegistryScript.RegistryFlow
open Values (Text)
open Symbols
open BigIntMethod (Origin Visits)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def count : Code Unit := .read fun t => .write t.count (.done ())

def equal : V → V → Code Bool
  | .token a,.token b =>
    let same := decide (a = b)
    .read fun s => .write (s.record (.equality a b same)) (.done same)
  | .primitive a,.primitive b => .done (Harness.same a b)
  | .fn i,.fn j => .done (Properties.same (.object i) (.object j))
  | .primitive _,_ | _,.primitive _ | .token _,_ | _,.token _ => .done false
  | _,_ => .blocked "unsupported equality"

theorem equal_effect (a b s) : effect (equal a b) s = compare s a b := by
  cases a <;> cases b <;> rfl

def checkEqual (a b : V) (expected : Bool) : Code Unit :=
  (equal a b).bind fun answer => if answer = expected then count else .blocked "wrong result"

theorem checked_equal (a b expected s) :
    effect (checkEqual a b expected) s =
      (step s (.compare (.literal a) (.literal b) expected)).map receipt := by
  rw [checkEqual]
  change _ = (do
    let (answer,t) ← compare s a b
    if answer = expected then return t.count else none).map receipt
  apply Flow.Linear.Gate.value (equal_effect a b s)
  intro answer t
  dsimp only
  by_cases eq : answer = expected
  · rw [ite_eq_left eq,ite_eq_left eq]; rfl
  · rw [ite_eq_right eq,ite_eq_right eq]; rfl

def normal (p : Code Result) (k : V → Code Unit) : Code Unit :=
  p.bind fun
  | .ok v => k v
  | .error _ => .blocked "expected normal completion"

theorem normal_effect {p : Code Result} {k : V → Code Unit} {s : State}
    {a : Option Output} {f : V → State → Option State} (first : effect p s = a)
    (later : ∀ v t, effect (k v) t = (f v t).map receipt) :
    effect (normal p k) s = (do
      let (.ok v,t) ← a | none
      f v t).map receipt := by
  rw [normal]
  apply Flow.Linear.Gate.value first
  intro out t
  cases out with
  | error => rfl
  | ok v => exact later v t

def catches (why : Fault) (p : Code Result) : Code Unit :=
  p.bind fun
  | .error e => if e = why then count else .blocked "wrong error constructor"
  | .ok _ => .blocked "expected abrupt completion"

def command : Statement → Code Unit
  | .bind x e => normal (expr e) fun v =>
    .read fun s => .write (s.bind x v) (.done ())
  | .compare x y expected => normal (expr x) fun a =>
    normal (expr y) fun b => checkEqual a b expected
  | .catches why x => catches why (expr x)

theorem command_effect (c s) : effect (command c) s = (step s c).map receipt := by
  cases c with
  | bind x e =>
    rw [command,step]
    apply normal_effect (expr_effect e s)
    intro v t
    rfl
  | compare x y expected =>
    rw [command,step]
    apply normal_effect (expr_effect x s)
    intro a t
    apply normal_effect (expr_effect y t)
    intro b u
    exact checked_equal a b expected u
  | catches why x =>
    rw [command,catches,step]
    apply Flow.Linear.Gate.value (expr_effect x s)
    intro out t
    cases out with
    | ok v => rfl
    | error e =>
      dsimp only
      by_cases eq : e = why
      · rw [ite_eq_left eq,ite_eq_left eq]; rfl
      · rw [ite_eq_right eq,ite_eq_right eq]; rfl

end JsProof.Test262.SymbolRegistryScript.RegistryFlow
