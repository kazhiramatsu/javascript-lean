import FlowClassSearchInput
import FlowClassSearchWrite
import Test262ArraySearch

/-! The request is built before any receiver coercion. A JS TypeError
    is accepted only by the explicit throw assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset truncate)

open Flow.Linear.Gate (allow found)

def call (c : Call) : Code (Objects.Completion V) :=
  (request c).bind fun r => Flow.IndexSearch.invoke methods ops r budget

theorem call_effect (c h) : effect (call c) h = c.eval h := by
  rw [call,Call.eval]
  apply receiving (request_effect c h)
  intro r t
  exact Flow.Linear.effect_of_implements (Flow.IndexSearch.invoke_iff models r budget) t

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

def command : Statement → Code Unit
  | .bind fresh id e => .read fun h =>
      insist (fresh || (ArrayScripts.lookup h id).isSome) <|
      (expression e).bind fun v => .read fun s => .write (ArrayScripts.declare s id v) (.done ())
  | .uninitialized id => .read fun h =>
      if (ArrayScripts.lookup h id).isSome then .done ()
      else .write (ArrayScripts.declare h id .undef) (.done ())
  | .write base key e => (term base).bind fun
    | .object i => .read fun s => fetch (key.eval s) fun k => (expression e).bind (update i k)
    | _ => .blocked "invalid assignment target"
  | .same neg a b =>
      (expression a).bind fun x =>
      (expression b).bind fun y => insist (ArrayScripts.same neg x y) (.done ())
  | .throws c => (call c).bind fun
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"

theorem command_effect (s h) : effect (command s) h = (step h s).map receipt := by
  cases s with
  | bind fresh id e =>
    rw [command,effect,step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect e h)
    intros
    rfl
  | uninitialized id =>
    rw [command,effect,step]
    cases (ArrayScripts.lookup h id).isSome <;> rfl
  | write base key e =>
    rw [command,step]
    apply Flow.Linear.Gate.value (term_effect base h)
    intro v t
    cases v with
    | object i =>
      rw [effect]
      apply found
      intro k
      apply Flow.Linear.Gate.value (expression_effect e t)
      intro x u
      exact update_effect i k x u
    | _ => rfl
  | same neg a b =>
    rw [command,step]
    apply Flow.Linear.Gate.value (expression_effect a h)
    intro x t
    apply Flow.Linear.Gate.value (expression_effect b t)
    intro y _
    dsimp only
    cases ArrayScripts.same neg x y <;> rfl
  | throws c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro result _
    cases result <;> rfl

end JsProof.Test262.SearchScripts.SearchFlow
