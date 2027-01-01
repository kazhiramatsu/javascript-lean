import FlowClassSymbolMethodProbe

/-! Only normally completed operands enter SameValue. The prototype
    assertion takes its symbol from the journal after operand evaluation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.SymbolMethod.MethodFlow
open SymbolPrototype
open SymbolRegistryScript (State V Output Fault)
open SymbolRegistryScript.RegistryFlow (Code expr expr_effect)
open Symbols (Pool Token)
open Flow.Linear (effect sequence fetch insist machine isolate effect_of_implements)
open Flow.Linear.Commands (receipt)

open SymbolRegistryScript.RegistryFlow (count normal normal_effect checkEqual checked_equal)
open Flow.Linear.Gate (found allow observed)

def command (prior : Pool) : Statement → Code Unit
  | .bind x arg => SymbolRegistryScript.RegistryFlow.command (.bind x arg)
  | .compare x y same => normal (query prior x) fun a =>
    normal (query prior y) fun b => checkEqual a b same
  | .typeError x => (query prior x).bind fun
    | .error .typeError => count
    | _ => .blocked "expected a local TypeError"
  | .prototype x same => normal (expr x) fun v =>
    .read fun t => fetch (brand v) fun token =>
    fetch (token.resolve (Symbols.replay [] t.history)) fun i =>
    insist (token.known t.history) <|
      (prototype i).bind fun actual => insist (decide (actual = same)) count

theorem prototype_check (v same t) :
    effect (.read fun (s : State) => fetch (brand v) fun token =>
      fetch (token.resolve (Symbols.replay [] s.history)) fun i =>
      insist (token.known s.history) <|
        (prototype i).bind fun actual => insist (decide (actual = same)) count) t =
    (do
      let some token := brand v | none
      let i ← token.resolve (Symbols.replay [] t.history)
      guard (token.known t.history && decide (prototypeTest i = same))
      return t.count).map receipt := by
  rw [effect]
  cases brand v with
  | none => rfl
  | some a =>
    dsimp only [fetch]
    cases a.resolve (Symbols.replay [] t.history) with
    | none => rfl
    | some i =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases a.known t.history with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl]
        apply observed (prototype_effect i t)
        apply allow
        intro _
        rfl

theorem command_effect (prior c s) : effect (command prior c) s = (step s c).map receipt := by
  cases c with
  | bind name x => exact SymbolRegistryScript.RegistryFlow.command_effect (.bind name x) s
  | compare x y same =>
    rw [command,step]
    apply normal_effect (query_effect prior x s)
    intro a t
    apply normal_effect (query_effect prior y t)
    intro b u
    exact checked_equal ..
  | typeError p =>
    rw [command,step]
    apply Flow.Linear.Gate.value (query_effect prior p s)
    intro status t
    cases status with
    | ok => rfl
    | error e => cases e <;> rfl
  | prototype x same =>
    rw [command,step]
    apply normal_effect (expr_effect x s)
    intro v t
    exact prototype_check v same t

end JsProof.Test262.SymbolMethod.MethodFlow
