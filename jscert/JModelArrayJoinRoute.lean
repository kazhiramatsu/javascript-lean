import JModelArrayJoinConvert
import FlowClassJoinRun
import FlowTypedJoinStringify

/-! Parameterize the call port by the element conversion program.
The recursive caller supplies a smaller program, including when
toString resolves to the built-in join method. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (asValue checked ops dispatch)
open Test262.JoinScripts.JoinFlow (methods models)

abbrev Convert := V → ResultCode Text

def Models (code : Convert) (render : Render) :=
  ∀ v h, effect (code v) h = render h v

variable {code : Convert} {render : Render}

def validate (code : Convert) (v : V) : ResultCode Text :=
  next (code v) fun s =>
    if (Values.Datum.text s).wellFormed then .done (.normal s)
    else .blocked "invalid string"

theorem valid_effect (ok : Models code render) (v h) :
    effect (validate code v) h = checked render h v := by
  rw [validate,Flow.ObjectEffect.next,checked]
  apply receiving (ok v h)
  intro out t
  cases out with
  | normal s =>
    dsimp only [Outcome.bind,Flow.ObjectEffect.continueWith]
    cases (Values.Datum.text s).wellFormed <;> rfl
  | _ => rfl

def schedule (code : Convert) : Flow.JoinSchedule.Methods JoinScripts.State Empty Empty :=
  ⟨methods,validate code⟩

theorem scheduled (ok : Models code render) :
    Flow.JoinSchedule.Models machine (schedule code) (ops render) := by
  refine ⟨models,?_⟩
  intro v h out t
  rw [Flow.Linear.runs_iff,schedule,valid_effect ok]
  rfl

def join (code : Convert) (self sep : V) : ResultCode V :=
  Flow.Coercion.transform (Flow.JoinSchedule.invoke (schedule code) self sep JoinScripts.budget)
    (Outcome.map asValue)

theorem join_effect (ok : Models code render) (self sep h) :
    effect (join code self sep) h = JoinScripts.join render h self sep :=
  effect_of_implements (Flow.ObjectEffect.map
    (Flow.JoinSchedule.invoke_iff (scheduled ok) self sep JoinScripts.budget)
    (Outcome.map asValue)) h

def route (code : Convert) (fn self : V) (args : List V) : ResultCode V :=
  Flow.Linear.insist args.isEmpty <|
    match fn with
    | .object i =>
      if i = Method.join.slot then join code self .undef
      else if i = ArrayScripts.objectString then .read fun h =>
        .done (.normal (JoinScripts.tag h self))
      else SearchEffects.HookFlow.fire i self
    | _ => .blocked "non-object method"

theorem route_effect (ok : Models code render) (fn self args h) :
    effect (route code fn self args) h = JoinScripts.call render h fn self args := by
  cases args with
  | cons => rfl
  | nil =>
    cases fn with
    | object i =>
      dsimp only [route,Flow.Linear.insist,List.isEmpty,JoinScripts.call,guard,Bind.bind,
        Option.bind,Pure.pure]
      rw [ite_eq_left rfl]
      by_cases joinId : i = Method.join.slot
      · rw [ite_eq_left joinId,ite_eq_left joinId,join_effect ok]
        cases JoinScripts.join render h self .undef <;> rfl
      · rw [ite_eq_right joinId,ite_eq_right joinId]
        by_cases objectId : i = ArrayScripts.objectString
        · rw [ite_eq_left objectId,ite_eq_left objectId]; rfl
        · rw [ite_eq_right objectId,ite_eq_right objectId]
          exact SearchEffects.HookFlow.fire_effect ..
    | _ => rfl

def dispatcher (code : Convert) : Flow.JoinDispatch.Methods JoinScripts.State Empty Empty :=
  ⟨methods,route code⟩

theorem routes (ok : Models code render) :
    Flow.JoinDispatch.Models machine (dispatcher code) (dispatch render) := by
  refine ⟨models,?_⟩
  intro fn self args h out t
  rw [Flow.Linear.runs_iff,dispatcher,route_effect ok]
  rfl

end JsProof.JSCert.Registered.ArrayJoinVM
