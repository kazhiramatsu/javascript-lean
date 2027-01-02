import FlowCallbackOrderWrite
import FlowClassJoinRun
import FlowTypedJoinStringify

/-!
Shared Array.prototype.toString dispatch for these heaps. Rendering
a single value is a parameter. Reading length, resolving join, repeated
element reads, separator insertion, concatenation, fallback to the
object tag and the recorded user-method call have their own plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallbackOrderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId)
open Objects
open GeneratorMeta (V key num)
open Values (Number Text)
open SortScripts (Realm)
open CallbackOrder (Setup Sign Schedule Admitted Correct Wrote elements slots descending
  base callback method dispatch)
variable {A B : Type} {strict : Bool} {h t u : Realm} {s : Setup}
  {xs ys : List Nat} {p : CallbackOrder.Program}
open Flow.Linear.Gate (receiving)
open SearchEffects.HookFlow (load load_effect)

abbrev Reply := Flow.ObjectEffect.Code SortScripts.State Empty Empty
open JoinScripts (Render checked)

def joinMethods (render : Render) :
    Flow.JoinSchedule.Methods SortScripts.State Empty Empty :=
  ⟨JoinScripts.JoinFlow.methods,fun v =>
    .action (fun h => checked render h v) "cannot convert array element"⟩

theorem joinModels (render) :
    Flow.JoinSchedule.Models machine (joinMethods render) (JoinScripts.ops render) := by
  refine ⟨JoinScripts.JoinFlow.models,?_⟩
  intro v h result t
  rw [runs_iff,joinMethods,action]
  rfl

def join (render : Render) (self sep : V) : Reply V :=
  Flow.Coercion.transform
    (Flow.JoinSchedule.invoke (joinMethods render) self sep JoinScripts.budget)
    (Outcome.map fun text => Objects.Value.primitive (.text text))

theorem join_eq (render self sep h) :
    effect (join render self sep) h = JoinScripts.join render h self sep :=
  effect_of_implements
    (Flow.ObjectEffect.map
      (Flow.JoinSchedule.invoke_iff (joinModels render) self sep JoinScripts.budget)
      (Outcome.map fun text => Objects.Value.primitive (.text text))) h

def invoke (render : Render) (fn self : V) (args : List V) : Reply V :=
  insist args.isEmpty <|
    match fn with
    | .object i =>
      if i = JoinScripts.Method.join.slot then join render self .undef
      else if i = ArrayScripts.objectString then .read fun h =>
        .done (.normal (JoinScripts.tag h self))
      else SearchEffects.HookFlow.fire i self
    | _ => .blocked "not callable"

theorem invoke_eq (render fn self args h) :
    effect (invoke render fn self args) h = JoinScripts.call render h fn self args := by
  cases args with
  | cons => rfl
  | nil =>
    cases fn with
    | object i =>
      dsimp only [invoke,insist,List.isEmpty,JoinScripts.call,guard,Bind.bind,
        Option.bind,Pure.pure]
      rw [ite_eq_left rfl]
      by_cases joinId : i = JoinScripts.Method.join.slot
      · rw [ite_eq_left joinId,ite_eq_left joinId]
        rw [join_eq]; cases JoinScripts.join render h self .undef <;> rfl
      · rw [ite_eq_right joinId,ite_eq_right joinId]
        by_cases objectId : i = ArrayScripts.objectString
        · rw [ite_eq_left objectId,ite_eq_left objectId]; rfl
        · rw [ite_eq_right objectId,ite_eq_right objectId]
          exact SearchEffects.HookFlow.fire_effect ..
    | _ => rfl

def hooks (render : Render) :
    Flow.JoinDispatch.Methods SortScripts.State Empty Empty :=
  ⟨JoinScripts.JoinFlow.methods,invoke render⟩

theorem hookModels (render) :
    Flow.JoinDispatch.Models machine (hooks render) (JoinScripts.dispatch render) := by
  refine ⟨JoinScripts.JoinFlow.models,?_⟩
  intro fn self args h result t
  rw [runs_iff,hooks,invoke_eq];rfl

end JsProof.Test262.CallbackOrderComposition
