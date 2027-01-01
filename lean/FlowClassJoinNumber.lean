import FlowClassSearchEffectsCall
import Test262JoinRealm

/-! The join and sort readers share length conversion. An ordinary
    object may invoke conversion hooks. A wrapped primitive is unboxed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.JoinScripts.JoinFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

abbrev Code := Flow.Linear.Code Realm
abbrev ResultCode := Flow.ObjectEffect.Code State Empty Empty

def primitive (x : V) : ResultCode ArraySearch.Offset :=
  match x with
  | .primitive (.text s) => fetch (NumericText.toNumber s) fun n =>
      .done (.normal (ArraySearch.truncate n))
  | _ => SearchEffects.HookFlow.primitive x

theorem primitive_effect (x h) : effect (primitive x) h = numericPrimitive h x := by
  have rest (v) := SearchEffects.HookFlow.primitive_effect v h
  cases x with
  | primitive d =>
    cases d with
    | text s =>
      rw [primitive,numericPrimitive]
      exact Reads.visit fun _ => rfl
    | _ => dsimp only [primitive,numericPrimitive]; exact rest _
  | _ => dsimp only [primitive,numericPrimitive]; exact rest _

def numeric : V → ResultCode ArraySearch.Offset
  | .object i => .read fun h =>
    if ordinary h i then next (Flow.Coercion.ordinary SearchEffects.HookFlow.coercion i .number) primitive
    else fetch (wrapper h i) fun d => primitive (.primitive d)
  | v => primitive v

theorem numeric_effect (v h) : effect (numeric v) h = JoinScripts.numeric h v := by
  cases v with
  | object i =>
    rw [numeric,effect,JoinScripts.numeric]
    cases ordinary h i with
    | false =>
      rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
      exact Reads.visit fun d => primitive_effect (.primitive d) h
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,Flow.ObjectEffect.next]
      apply receiving (Flow.Linear.effect_of_implements
        (Flow.Coercion.ordinary_iff SearchEffects.HookFlow.coerces i .number) h)
      intro out t
      cases out with
      | normal x => exact primitive_effect x t
      | _ => rfl
  | symbol id => exact primitive_effect (.symbol id) h
  | primitive d => exact primitive_effect (.primitive d) h

def box : V → ResultCode ObjectId
  | .symbol _ => .blocked "symbol receiver"
  | v => SearchEffects.HookFlow.methods.box v

def methods : Flow.IndexSearch.Methods State Empty Empty :=
  {SearchEffects.HookFlow.methods with box := box,convert := numeric}

theorem models : Flow.IndexSearch.Models machine methods base := by
  refine ⟨?_,SearchEffects.HookFlow.models.get,SearchEffects.HookFlow.models.has,?_⟩
  · intro v
    cases v with
    | symbol => exact Implements.blocked _
    | primitive d => exact SearchEffects.HookFlow.models.box (.primitive d)
    | object i => exact SearchEffects.HookFlow.models.box (.object i)
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,numeric_effect]
    rfl

end JsProof.Test262.JoinScripts.JoinFlow
