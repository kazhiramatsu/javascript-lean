import FlowClassSearchEffectsAccess

/-! ToPrimitive with number hint. The candidate getter and the call it
    returns may both mutate the heap used for the second candidate. -/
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

def methodCall (callee self : V) (args : List V) : ResultCode V :=
  match callee with
  | .object i =>
    insist args.isEmpty <|
      if i = valueOfId then .done (.normal self)
      else if i = ArrayScripts.objectString then .done (.normal (.primitive (.text tag)))
      else fire i self
  | _ => .blocked "non-object method"

theorem methodCall_effect (callee self args h) :
    effect (methodCall callee self args) h = applyMethod h callee self args := by
  cases callee with
  | object i =>
    rw [methodCall,applyMethod]
    apply allowed
    intro _
    by_cases valueOf : i = valueOfId
    · rw [ite_eq_left valueOf,ite_eq_left valueOf]; rfl
    rw [ite_eq_right valueOf,ite_eq_right valueOf]
    by_cases string : i = ArrayScripts.objectString
    · rw [ite_eq_left string,ite_eq_left string]; rfl
    rw [ite_eq_right string,ite_eq_right string]
    exact fire_effect i self h
  | _ => rfl

def coercion : Flow.Coercion.Methods State Empty Empty where
  get := load
  callable := callable
  call := methodCall

theorem coerces : Flow.Coercion.Models machine coercion conversion := by
  constructor
  · intro i k h a t
    rw [Flow.Linear.runs_iff,coercion,load_effect]
    rfl
  · intros; rfl
  · intro fn self args h a t
    rw [Flow.Linear.runs_iff,coercion,methodCall_effect]
    rfl

def primitive (v : V) : ResultCode Offset :=
  match v with
  | .object _ => .blocked "expected a primitive"
  | .primitive (.text s) => if s = tag then .done (.normal (.natural 0))
      else base.embed (SearchScripts.SearchFlow.number v)
  | _ => base.embed (SearchScripts.SearchFlow.number v)

theorem primitive_effect (v h) : effect (primitive v) h = primitiveOffset h v := by
  have common := shared (h := h) (SearchScripts.SearchFlow.number_effect v (project h))
  cases v with
  | object => rfl
  | symbol => exact common
  | primitive d =>
    cases d with
    | text s =>
      rw [primitive,primitiveOffset]
      by_cases same : s = tag
      · rw [ite_eq_left same,ite_eq_left same]; rfl
      rw [ite_eq_right same,ite_eq_right same]
      exact common
    | _ => exact common

def numericObject (i : ObjectId) : ResultCode Offset :=
  Flow.ObjectEffect.next (Flow.Coercion.ordinary coercion i .number) primitive

theorem numeric_effect (i h) : effect (numericObject i) h = numeric h i := by
  rw [numericObject,Flow.ObjectEffect.next,numeric]
  apply receiving (Flow.Linear.effect_of_implements
    (Flow.Coercion.ordinary_iff coerces i .number) h)
  intro result t
  cases result with
  | normal v => exact primitive_effect v t
  | _ => rfl

theorem numeric_failure {h t : Realm} {i e}
    (abort : Conversion.Ordinary conversion h i .number (.throwValue e,t)) :
    Runs machine (numericObject i) h (.throwValue e) t := by
  rw [Flow.Linear.runs_iff,numeric_effect]
  exact numeric_throws abort

end JsProof.Test262.SearchEffects.HookFlow
