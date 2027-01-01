import FlowClassEventsRead
import FlowClassJournal
import FlowClassLinearGuard
import FlowClassLinearScope
import Test262Defaults

/-! Resolve each actual in the caller and each default expression in
    the callee. An uninitialized local masks the global of that name,
    while an absent name leaves the checked domain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

abbrev Code := Flow.Linear.Code Env
def outer (gs : Globals) : Env := ⟨gs,[]⟩

def load (name : String) : Code (Status Item) :=
  .read fun e =>
  match lookup name e.locals with
  | some none => .done (.raised .reference)
  | some (some v) => .done (.value v)
  | none => fetch (lookup name e.globals) fun v => .done (.value v)

theorem load_effect (x e) : Reads e (load x) (e.read x) := by
  rw [Reads,load,effect,Env.read,Env.cell]
  cases lookup x e.locals with
  | none => cases lookup x e.globals <;> rfl
  | some item => cases item <;> rfl

def input : Input → Code (Status Item)
  | .constant v => .done (.value v)
  | .localRef x => load x

theorem input_effect (x e) : Reads e (input x) (x.eval e) := by
  cases x with
  | constant => rfl
  | localRef => exact load_effect ..

def actual (x : Input) : Code Item :=
  (input x).bind fun
  | .value v => .done v
  | .raised _ => .blocked "abrupt argument"

def itemOf (e : Env) (x : Input) : Option Item := do
  let .value v ← x.eval e | none
  return v

theorem actual_effect (e x) : Reads e (actual x) (itemOf e x) := by
  rw [actual,itemOf]
  apply (input_effect x e).bind
  intro status
  cases status <;> rfl

def arguments := Flow.Events.compile actual

theorem argument_list (gs xs) : Reads (outer gs) (arguments xs) (actuals gs xs) := by
  apply Flow.Linear.Query.read_all (actual_effect (outer gs)) rfl
  intro x rest
  rw [actuals,itemOf,outer]
  cases x.eval ⟨gs,[]⟩ with
  | none => rfl
  | some status => cases status <;> rfl

def bump (x : String) : Code (Status Item) :=
  (load x).bind fun
  | .raised k => .done (.raised k)
  | .value (.num n) =>
    if n < 9007199254740991 then .read fun e =>
      .write (e.write x (.num (n+1))) (.done (.value (.num (n+1))))
    else .blocked "increment beyond exact range"
  | _ => .blocked "numeric increment required"

theorem bumped (x e) : effect (bump x) e = e.bump x := by
  rw [bump,Env.bump]
  apply (load_effect x e).then_do
  intro status
  cases status with
  | raised => rfl
  | value v =>
    cases v with
    | num n =>
      dsimp only
      by_cases small : n < 9007199254740991
      · rw [ite_eq_left small,ite_eq_left small]; rfl
      rw [ite_eq_right small,ite_eq_right small]; rfl
    | _ => rfl

def initializer : Initializer → Code (Status Item)
  | .atom a => input a
  | .increment x => bump x
  | .throwHarness => .done (.raised .harness)

theorem init_effect (expr e) : effect (initializer expr) e = expr.eval e := by
  cases expr with
  | atom a =>
    have seen := input_effect a e
    unfold Reads at seen
    rw [initializer,seen,Initializer.eval]
    cases a.eval e <;> rfl
  | increment => exact bumped ..
  | throwHarness => rfl

end JsProof.Test262.Defaults.ParameterFlow
