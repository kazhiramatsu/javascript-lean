import FlowClassSearchEffectsDefine
import Test262SearchEffectsActions

/-! Execute the body of a getter or conversion method, including captured
    writes, deletion, and fresh error allocation on the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def raise (kind : Fault) : ResultCode A := emit fun h => raised h kind

def finish : Code (Objects.Completion Unit) := .done (.normal ())

def action : Action → ResultCode Unit
  | .assign id v => .read fun h =>
      insist (SearchEffects.lookup h id).isSome <|
      (term v).bind fun x => .read fun t => .write (bindName t id x) finish
  | .increment id => .read fun h =>
      fetch (SearchEffects.lookup h id) fun
      | .primitive (.number x) => fetch (SearchScripts.naturalIndex x) fun n =>
          insist (decide (n < 2^53)) <|
          .write (bindName h id (.primitive (.number (.ofNat (n+1))))) finish
      | _ => .blocked "expected numeric counter"
  | .write a key b => (term a).bind fun
      | .object i => .read fun t => fetch (key.eval (project t)) fun k =>
          (term b).bind fun v => (update i k v).bind fun _ => finish
      | _ => .blocked "write on non-object"
  | .remove a key => (term a).bind fun
      | .object i => .read fun t => fetch (key.eval (project t)) fun k =>
          (erase i k).bind fun _ => finish
      | _ => .blocked "delete on non-object"
  | .rejectIf name reason => .read fun h =>
      fetch (flag h name) fun yes => if yes then raise reason else finish

theorem action_effect (a h) : effect (action a) h = a.run h := by
  cases a with
  | assign id x =>
    rw [action,effect,Action.run]
    apply allowed
    intro _
    apply receiving (term_effect x h)
    intros
    rfl
  | increment name =>
    rw [action,effect,Action.run]
    apply Reads.visit
    intro v
    rcases v with (_|_|_|num|_|_)|_|_ <;> try rfl
    apply Reads.visit
    intro n
    unfold guard
    by_cases safe : n < 2^53
    · rw [ite_eq_left safe,decide_eq_true safe]; rfl
    · rw [ite_eq_right safe,decide_eq_false safe]; rfl
  | write a key b =>
    rw [action,Action.run]
    apply receiving (term_effect a h)
    intro x t
    cases x with
    | object i =>
      rw [effect]
      apply Reads.visit
      intro k
      apply receiving (term_effect b t)
      intro y u
      apply Flow.Linear.Gate.changed (update_effect i k y u)
      intro _
      rfl
    | _ => rfl
  | remove a key =>
    rw [action,Action.run]
    apply receiving (term_effect a h)
    intro x t
    cases x with
    | object i =>
      rw [effect]
      apply Reads.visit
      intro k
      apply Flow.Linear.Gate.changed (erase_effect i k t)
      intro _
      rfl
    | _ => rfl
  | rejectIf =>
    rw [action,effect,Action.run]
    apply Reads.visit
    intro b
    cases b <;> rfl

end JsProof.Test262.SearchEffects.HookFlow
