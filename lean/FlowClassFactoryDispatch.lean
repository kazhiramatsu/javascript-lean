import FlowClassFactorySetup
import Test262StringFactoryRun

/-! A dynamic closure reads from the actual receiver, or allocates a fresh boxed Number. Dispatch by identity falls back to the inherited conversion table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch insist expectTrue Confirms)
open StringScripts (World State codec)
open StringScripts.StringFlow (V OutcomeCode)
open StringCalls (lastMethod)
open StringAbrupt (site)

open StringScripts.StringFlow (get_effect basic basic_effect)
open StringSplitOrder.OrderFlow (methods models dispatch dispatch_effect)

def closure (recv : V) : Closure → OutcomeCode V
  | .valueText =>
    match recv with
    | .object i =>
      (StringScripts.StringFlow.get i valueKey).bind fun
        | .normal (.primitive d) =>
          fetch (codec.render d) fun s => insist (Strings.allowed s) (.done (.normal (.primitive (.text s))))
        | _ => .blocked "the receiver field is not primitive data"
    | _ => .blocked "expected an object receiver"
  | .numberObject => (basic (.boxed (.datum (.number .posZero)))).bind fun v => .done (.normal v)

theorem closure_effect (recv c h) : effect (closure recv c) h = invoke h recv c := by
  cases c with
  | valueText =>
    cases recv with
    | object i =>
      dsimp only [closure,invoke]
      apply Flow.Linear.Gate.receiving (get_effect i valueKey h)
      intro result t
      cases result with
      | normal v =>
        cases v with
        | primitive d =>
          dsimp only
          cases codec.render d with
          | none => rfl
          | some s =>
            dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
            cases Strings.allowed s <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | numberObject =>
    rw [closure,invoke]
    apply Flow.Linear.Gate.receiving (basic_effect _ h)
    exact fun _ _ => rfl

def invokeMethod (f : Frame) (fn recv : V) : OutcomeCode V :=
  match f.find fn with
  | none => dispatch f.scope.methods fn recv
  | some c => closure recv c

theorem invoke_effect (f fn recv args h) :
    effect (invokeMethod f fn recv) h = f.ops.conversion.call h fn recv args := by
  rw [invokeMethod]
  cases hit : f.find fn with
  | none => exact (dispatch_effect _ _ _ args h).trans (forwarded hit h recv args).symm
  | some c => exact (closure_effect ..).trans (called hit h recv args).2.symm

def hooks (f : Frame) : Flow.Coercion.Methods State Empty Empty :=
  {methods f.scope.methods with
    callable := fun h v => (f.find v).isSome || (methods f.scope.methods).callable h v
    call := fun fn recv _ => invokeMethod f fn recv}

def strings (f : Frame) : Flow.StringPlan.Methods State :=
  ⟨hooks f,StringScripts.StringFlow.plain.regexp⟩

theorem string_models (f : Frame) : Flow.StringPlan.Models (strings f) f.ops := by
  refine ⟨⟨(models f.scope.methods).get,fun _ _ => rfl,?_⟩,StringScripts.StringFlow.plain_models.probe⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff,strings,hooks]
  exact (invoke_effect f fn recv args h) ▸ Iff.rfl

end JsProof.Test262.StringFactory.FactoryFlow
