import FlowClassSearchEffectsInput
import FlowClassSearchEffectsNumber
import Test262SearchEffects

/-! Run the common array search program against the hook-aware heap.
    Tests inspect the outcome and the final store from that same run. -/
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

def number (v : V) : ResultCode Offset :=
  match v with
  | .object i => .read fun h =>
    if ordinary h i || i == ArrayScripts.objectProto then numericObject i
    else insist (pureObject h i) (base.embed (SearchScripts.SearchFlow.number v))
  | _ => primitive v

theorem number_effect (v h) : effect (number v) h = convert h v := by
  cases v with
  | object i =>
    rw [number,effect,convert]
    cases ordinary h i || i == ArrayScripts.objectProto with
    | true => exact numeric_effect i h
    | false =>
      cases pureObject h i with
      | false => rfl
      | true =>
        exact shared (h := h) (SearchScripts.SearchFlow.number_effect (.object i) (project h))
  | symbol id => exact primitive_effect (.symbol id) h
  | primitive d => exact primitive_effect (.primitive d) h

def methods : Flow.IndexSearch.Methods State Empty Empty where
  box v := base.embed (SearchScripts.SearchFlow.wrapped v)
  get := load
  has := SearchScripts.SearchFlow.has
  convert := number

theorem models : Flow.IndexSearch.Models machine methods ops := by
  constructor
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,shared (h := h)
      (SearchScripts.SearchFlow.wrapped_effect v (project h))]
    rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,load_effect]
    rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,SearchScripts.SearchFlow.has_effect]
    rfl
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,number_effect]
    rfl

def call (c : Call) : ResultCode V :=
  (request c).bind fun r => Flow.IndexSearch.invoke methods ops r SearchScripts.budget

theorem call_effect (c h) : effect (call c) h = c.eval h := by
  rw [call,Call.eval]
  apply receiving (request_effect c h)
  intro r t
  exact Flow.Linear.effect_of_implements
    (Flow.IndexSearch.invoke_iff models r SearchScripts.budget) t

theorem invocation {h c a t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call c) h) (Flow.VM.start (.done a) t) ↔
      Invoked h c (a,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]

def expression : Expr → Code V
  | .input a => input a
  | .search c => (call c).bind fun
    | .normal v => .done v
    | _ => .blocked "expected a normal search"

theorem expression_effect (e h) : effect (expression e) h = e.eval h := by
  cases e with
  | input a => exact input_effect a h
  | search c =>
    rw [expression,Expr.eval]
    apply receiving (call_effect c h)
    intro result _
    cases result <;> rfl

end JsProof.Test262.SearchEffects.HookFlow
