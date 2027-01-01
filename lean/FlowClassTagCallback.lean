import FlowClassTagRevoke

/-! All callbacks record their actual receiver and arguments.
    A supported throw is a value of the completion type. Only a blocked
    internal path reaches the model's invalid marker. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def invalidPlan {A : Type} : Code (Objects.Completion A) :=
  .read fun h => .write {h with extra := {h.extra with invalid := true}} (.done (.throwValue .undef))

def executeBody : Callback → List V → Code Answer
  | .getter .fail,[] =>
    .read fun h => .write (h.allocate testError).2 (.done (.throwValue (.object h.nodes.length)))
  | .getter .blank,[] => (create ordinary).bind fun v => .done (.normal v)
  | .getter (.wrapped s),[] =>
    (object .call (.primitive (.text s))).bind fun v => .done (.normal v)
  | .selfRevoke x,[.object _,.symbol 0,.object _] =>
    (release x).bind fun _ => .done (.normal .undef)
  | _,_ => .blocked "unsupported callback arguments"

theorem executed_body (action args h) :
    effect (executeBody action args) h = execute h action args := by
  cases action with
  | revoke => rfl
  | getter body =>
    cases args with
    | cons => cases body <;> rfl
    | nil =>
      cases body with
      | wrapped s =>
        rw [executeBody,sequence,object_effect,execute.eq_def]
        dsimp only
        cases objectCall h .call (.primitive (.text s)) with
        | none => rfl
        | some p => cases p; rfl
      | _ => rfl
  | selfRevoke x =>
    rcases args with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | tail⟩⟩⟩ <;> try rfl
    all_goals cases a <;> try rfl
    all_goals cases b <;> try rfl
    all_goals (rename_i n; cases n <;> try rfl)
    all_goals cases c <;> try rfl
    rw [executeBody,sequence,released]
    change _ = (do
      let t ← revokeHandle h x
      return ((.normal .undef : Answer),t))
    cases revokeHandle h x <;> rfl

def invokeBody (fn : ObjectId) (receiver : V) (args : List V) : Code Answer :=
  .read fun h =>
  (note (.callback fn receiver args)).bind fun _ =>
  if fn == iteratorGetter && args.isEmpty then .done (.normal (str "Iterator"))
  else fetch (callback h fn) fun cb => executeBody cb args

theorem invoked_body (fn recv args h) :
    effect (invokeBody fn recv args) h = invoke fn recv args h := by
  rw [invokeBody,effect,sequence,invoke]
  cases fn == iteratorGetter && args.isEmpty with
  | true => rfl
  | false =>
    cases callback h fn with
    | none => rfl
    | some cb => exact executed_body cb args _

def fire (fn : ObjectId) (receiver : V) (args : List V) : Code Answer :=
  Flow.Linear.onBlocked (invokeBody fn receiver args) invalidPlan

theorem fire_effect (fn recv args h) :
    effect (fire fn recv args) h = some (call fn recv args h) := by
  rw [fire,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,invoked_body,call]
  cases invoke fn recv args h <;> rfl

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire call := by
  intro fn recv args h result t
  rw [Flow.Linear.runs_iff,fire_effect]

end JsProof.Test262.ObjectTag.TagFlow
