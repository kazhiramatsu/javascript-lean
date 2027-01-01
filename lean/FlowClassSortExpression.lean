import FlowClassSortCall

/-! The value and the post-expression heap travel together. Own
    queries inspect the receiver, membership follows the prototype chain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

def expression (env : Context) : Expr → Code V
  | .input arg => input env arg
  | .invoke c => result env c
  | .instanceOf c kind => (result env c).bind fun v => .read fun t =>
    fetch (kind.test t v) fun b => .done (ArrayCallback.boolean b)
  | .own id k => EditScripts.EditFlow.own id k Option.isSome
  | .member id k => .read fun h => fetch (SearchEffects.lookup h id) fun
    | .object i => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
      .done (ArrayCallback.boolean hit.isSome)
    | _ => .blocked "invalid property base"
  | .frozen arg => (input env arg).bind fun
    | .object i => (EditScripts.EditFlow.restrict i true).bind fun _ => .done (.object i)
    | _ => .blocked "invalid freeze target"

theorem expression_effect (env e h) : effect (expression env e) h = e.eval env h := by
  cases e with
  | input v => exact input_effect env v h
  | invoke c => exact result_effect env c h
  | instanceOf c kind =>
    rw [expression,Expr.eval]
    apply receiving (result_effect env c h)
    intro v t
    rw [effect]
    exact Reads.visit fun _ => rfl
  | own id k =>
    rw [expression,EditScripts.EditFlow.own,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object => exact Reads.visit fun _ => rfl
    | _ => rfl
  | member id k =>
    rw [expression,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object i => exact (located i k h).then_do fun _ => rfl
    | _ => rfl
  | frozen arg =>
    rw [expression,Expr.eval]
    apply receiving (input_effect env arg h)
    intro v t
    cases v with
    | object i =>
      apply Flow.Linear.Gate.changed (EditScripts.EditFlow.restrict_effect i true t)
      intros
      rfl
    | _ => rfl

theorem computes {env e v h t} : Runs machine (expression env e) h v t ↔ Computes env h e v t := by
  rw [Flow.Linear.runs_iff,expression_effect,expr_iff]

def compareWith (env : Context) (a b : Expr) (pred : V → V → Bool) : Code Unit :=
  (expression env a).bind fun x =>
  (expression env b).bind fun y => insist (pred x y) (.done ())

theorem compared (env a b pred h) :
    effect (compareWith env a b pred) h = (compare env h a b pred).map receipt := by
  rw [compareWith,compare]
  apply Flow.Linear.Gate.value (expression_effect env a h)
  intro x t
  apply Flow.Linear.Gate.value (expression_effect env b t)
  intro y _
  dsimp only
  cases pred x y <;> rfl

def observe (env : Context) (a b : Expr) : Code Unit :=
  (expression env a).bind fun
  | .object i => (expression env b).bind fun
    | .object j => RangeScripts.RangeFlow.checkElements i j budget
    | _ => .blocked "invalid comparison target"
  | _ => .blocked "invalid comparison subject"

theorem observed (env a b h) :
    effect (observe env a b) h = (SortScripts.observe env h a b).map receipt := by
  rw [observe,SortScripts.observe]
  apply Flow.Linear.Gate.value (expression_effect env a h)
  intro lhs t
  cases lhs with
  | object i =>
    apply Flow.Linear.Gate.value (expression_effect env b t)
    intro rhs u
    cases rhs with
    | object j => exact RangeScripts.RangeFlow.elements_effect i j budget u
    | _ => rfl
  | _ => rfl

end JsProof.Test262.SortScripts.SortFlow
