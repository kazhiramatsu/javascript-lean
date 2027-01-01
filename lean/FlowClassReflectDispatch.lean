import FlowClassReflectHooks

/-! Select the object's actual internal method on the heap after
    conversion. A throwing trap and an ordinary accessor use the
    same callback implementation and error prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ReflectAbrupt.AbruptFlow
open Objects
open Objects.Reflection (Action Method)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def perform (i : ObjectId) (a : Action) : Code Status :=
  .read fun s => match live s i with
  | .ordinary =>
    insist (available s a) (Flow.Reflected.ordinary root fire i a)
  | .live target handler => Flow.Reflected.trapped root fire invokeFn target handler a
  | .revoked => .done .typeError

theorem performed (i a s) : effect (perform i a) s = dispatch s i a := by
  rw [perform,effect,dispatch]
  cases live s i with
  | ordinary =>
    cases available s a with
    | false => rfl
    | true => exact effect_of_implements (Flow.Reflected.ordinary_iff dispatches ..) s
  | live => exact effect_of_implements (Flow.Reflected.trapped_iff dispatches invokes ..) s
  | revoked => rfl

def methods : Flow.Reflected.Methods State Empty Empty := ⟨convert,fire,perform⟩

theorem model : Flow.Reflected.Models machine methods ops := by
  refine ⟨converts,dispatches,?_⟩
  intro i a h out t
  rw [Flow.Linear.runs_iff]
  exact (congrArg (fun r => r = some (out,t)) (performed i a h)).to_iff

def reflected (m : Method) (target : V) (args : List V) : Code Status :=
  Flow.Reflected.run ops methods m target args

theorem reflected_effect (m target args s) :
    effect (reflected m target args) s = Reflection.run ops s m target args :=
  effect_of_implements (Flow.Reflected.run_iff model ..) s

theorem reflected_iff {m target args s out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (reflected m target args) s)
      (Flow.VM.start (.done out) t) ↔ Reflection.Executes ops s m target args (out,t) :=
  Flow.Reflected.trace _ model

def handle (e : Expected) (out : Status) : Code Unit :=
  .read fun h =>
  insist (!h.extra.invalid) <|
  match e,out with
  | .typeError,.typeError => .done ()
  | .testError,.throwValue (.object i) =>
    fetch (h.node i) fun o => insist (decide (o.prototype = some errorProto)) (.done ())
  | _,_ => .blocked "unexpected Reflect completion"

theorem handled_effect (e out h) :
    effect (handle e out) h = (handles e (out,h)).map receipt := by
  unfold handle handles
  rw [effect]
  apply allow
  intro _
  cases e with
  | typeError => cases out <;> rfl
  | testError =>
    cases out with
    | throwValue v =>
      cases v with
      | object i =>
        apply found
        intro o
        apply allow
        exact fun _ => rfl
      | _ => rfl
    | _ => rfl

def assertion (e : Expected) (m : Method) (args : List Argument) : Code Unit :=
  (Flow.Events.compile arg args).bind fun
  | [] => .blocked "missing target"
  | target::vs =>
    .read fun s =>
    insist (supported s m (target::vs)) <|
    (reflected m target vs).bind (handle e)

theorem assert_effect (e m args h) :
    effect (assertion e m args) h = (test h e m args).map receipt := by
  rw [assertion,test]
  apply value (args_effect args h)
  intro values s
  cases values with
  | nil => rfl
  | cons target vs =>
    dsimp only [effect]
    apply allow
    intro _
    apply value (reflected_effect m target vs s)
    exact fun out t => handled_effect e out t

theorem assert_iff {e m args h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (assertion e m args) h)
      (Flow.VM.start (.done ()) t) ↔ Tested h e m args t :=
  (Flow.Linear.Commands.trace (assert_effect e m args h)).trans tested_iff

end JsProof.Test262.ReflectAbrupt.AbruptFlow
