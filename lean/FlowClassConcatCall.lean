import FlowClassConcatInput

/-! Get the selected method before explicit receiver evaluation. Argument
    expressions complete before construction and spreadability checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

def methods : Flow.ConcatSchedule.Methods State Empty Empty where
  range := { RangeScripts.RangeFlow.methods with
    edit := { EditScripts.EditFlow.methods with allocate := create } }
  symbol := 0
  isArray i := .read fun h => .done (.normal (branded h i))

theorem models : Flow.ConcatSchedule.Models machine methods ops := by
  have same := RangeScripts.RangeFlow.models
  refine ⟨⟨⟨same.edit.base,?_,same.edit.create,same.edit.put,same.edit.erase⟩,
    same.fresh,same.overflow⟩,rfl,?_⟩
  · intro i n h out t
    rw [Flow.Linear.runs_iff]
    change effect (create i n) h = some (out,t) ↔ allocate h i n = some (out,t)
    rw [create_effect]
  · intro i h out t
    rw [Flow.Linear.runs_iff]
    rfl

def receiver (i : ObjectId) (c : Call) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some a => input a

theorem receiver_effect (i c h) : effect (receiver i c) h = c.receiver h i := by
  rw [receiver,Call.receiver]
  cases c.explicit with
  | none => rfl
  | some a => exact input_effect a h

def request (c : Call) : Code Request :=
  (input c.holder).bind fun
  | .object i =>
    (load i key).bind fun
    | .normal (.object fn) =>
      insist (decide (fn = slot)) <|
      (receiver i c).bind fun self =>
      (Flow.Events.compile input c.args).bind fun args =>
        .done ⟨self,args⟩
    | _ => .blocked "method lookup failed"
  | _ => .blocked "invalid method holder"

theorem request_effect (c h) : effect (request c) h = c.request h := by
  rw [request,Call.request]
  apply receiving (input_effect c.holder h)
  intro holder ready
  cases holder with
  | object i =>
    apply receiving (load_effect i key ready)
    intro result t
    rcases result with (_|fn|_)|_|_ <;> try rfl
    apply EditScripts.EditFlow.require
    intro _
    apply receiving (receiver_effect i c t)
    intro _ u
    apply receiving (SearchEffects.HookFlow.list_effect input_effect c.args u)
    intros
    rfl
  | _ => rfl

def call (c : Call) : Code (Objects.Completion V) :=
  (request c).bind fun r => Flow.ConcatSchedule.invoke methods .stream r.receiver r.args budget

theorem call_effect (c h) : effect (call c) h = c.eval h := by
  rw [call,Call.eval]
  apply receiving (request_effect c h)
  intro r t
  exact Flow.Linear.effect_of_implements (Flow.ConcatSchedule.request_iff models r.receiver r.args budget) t

theorem invocation {h c a t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call c) h) (Flow.VM.start (.done a) t) ↔
      Invoked h c (a,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]

def result (c : Call) : Code V :=
  (call c).bind fun
  | .normal v => .done v
  | _ => .blocked "unexpected concat exception"

theorem result_effect (c h) : effect (result c) h = normal h c := by
  rw [result,normal]
  apply receiving (call_effect c h)
  intro status _
  cases status <;> rfl

end JsProof.Test262.ConcatScripts.ConcatFlow
