import FlowClassRangeCall

/-! Separate getter definition, own-property observation, prototype
    search and frozen-object updates from evaluation of their operands. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RangeScripts.RangeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

def getter (i : ObjectId) (k : Key) (body : SearchEffects.Program) (config : Option Bool) :
    Code Unit :=
  .read fun h => fetch (h.node i) fun o =>
    let previous := o.own k
    insist ((previous.map Descriptor.configurable).getD o.extensible) <|
    (HookFlow.member previous config (.getter (.simple body))).bind (HookFlow.setSlot i o k)

theorem getter_effect (i k body config h) :
    effect (getter i k body config) h = (defineGetter h i k body config).map receipt := by
  rw [getter,effect,defineGetter]
  apply found
  intro o
  apply allow
  intro _
  apply Flow.Linear.Gate.value (HookFlow.member_effect (o.own k) config (.getter (.simple body)) h)
  intro d t
  exact HookFlow.slot_effect i o k d t

def expression : Expr → Code V
  | .input arg => input arg
  | .invoke c => result c
  | .instanceOf c kind => (result c).bind fun v => .read fun t =>
    fetch (kind.test t v) fun b => .done (ArrayCallback.boolean b)
  | .typeMethod m => (value ArrayScripts.arrayProto (key m)).bind fun
    | .object fn => insist (decide (fn = slot m)) <| .read fun t =>
      .done (CallbackScripts.stringValue (CallbackScripts.typeName t (.object fn)))
    | _ => .blocked "method is not an object"
  | .own neg id k => EditScripts.EditFlow.own id k fun d =>
    if neg then d.isNone else d.isSome
  | .member id k => .read fun h => fetch (SearchEffects.lookup h id) fun
    | .object i => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
      .done (ArrayCallback.boolean hit.isSome)
    | _ => .blocked "invalid property base"
  | .defined arg k body config => (input arg).bind fun
    | .object i => (getter i k body config).bind fun _ => .done (.object i)
    | _ => .blocked "getter base"
  | .frozen arg => (input arg).bind fun
    | .object i => (EditScripts.EditFlow.restrict i true).bind fun _ => .done (.object i)
    | _ => .blocked "freeze base"
  | .arrayBrand id => EditScripts.EditFlow.expression (.brand id)

theorem expression_effect (e h) : effect (expression e) h = e.eval h := by
  cases e with
  | input v => exact input_effect v h
  | invoke c => exact result_effect c h
  | instanceOf c kind =>
    rw [expression,Expr.eval]
    apply receiving (result_effect c h)
    intro v t
    rw [effect]
    apply Reads.visit
    intros
    rfl
  | typeMethod m =>
    rw [expression,Expr.eval]
    apply receiving (value_effect ArrayScripts.arrayProto (key m) h)
    intro v t
    cases v with
    | object =>
      apply EditScripts.EditFlow.require
      intros
      rfl
    | _ => rfl
  | own neg id k =>
    rw [expression,EditScripts.EditFlow.own,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object =>
      apply Reads.visit
      intros
      rfl
    | _ => rfl
  | member id k =>
    rw [expression,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object i =>
      have searched : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length)
          (search h i k h.nodes.length) :=
        Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
      apply searched.then_do
      intros
      rfl
    | _ => rfl
  | defined arg k body config =>
    rw [expression,Expr.eval]
    apply receiving (input_effect arg h)
    intro v t
    cases v with
    | object i =>
      apply changed (getter_effect i k body config t)
      intros
      rfl
    | _ => rfl
  | frozen arg =>
    rw [expression,Expr.eval]
    apply receiving (input_effect arg h)
    intro v t
    cases v with
    | object i =>
      apply changed (EditScripts.EditFlow.restrict_effect i true t)
      intros
      rfl
    | _ => rfl
  | arrayBrand id => exact EditScripts.EditFlow.expression_effect (.brand id) h

theorem computes {e v h t} : Runs machine (expression e) h v t ↔ Computes h e v t := by
  rw [Flow.Linear.runs_iff,expression_effect,expr_iff]

end JsProof.Test262.RangeScripts.RangeFlow
