import FlowClassSortMethods

/-! Each invocation resolves the original method object before
    evaluating the optional receiver and the arguments left-to-right. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

def receiver (env : Context) (i : ObjectId) (c : Call) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some a => input env a

theorem receiver_effect (env i c h) : effect (receiver env i c) h = c.receiver env h i := by
  rw [receiver,Call.receiver]
  cases c.explicit with
  | none => rfl
  | some a => exact input_effect env a h

def request (env : Context) (c : Call) : Code ArraySort.Request :=
  (input env c.holder).bind fun
  | .object i =>
    (load env i (key c.method)).bind fun
    | .normal (.object fn) =>
      insist (decide (fn = slot c.method)) <|
      (receiver env i c).bind fun self =>
      (Flow.Events.compile (input env) c.args).bind fun args =>
        .done ⟨c.method,self,args.head?.getD .undef⟩
    | _ => .blocked "method lookup failed"
  | _ => .blocked "invalid method holder"

theorem requested (env c h) : effect (request env c) h = c.request env h := by
  rw [request,Call.request]
  apply receiving (input_effect env c.holder h)
  intro holder ready
  cases holder with
  | object i =>
    apply receiving (load_effect env i (key c.method) ready)
    intro result t
    rcases result with (_|fn|_)|_|_ <;> try rfl
    apply EditScripts.EditFlow.require
    intro _
    apply receiving (receiver_effect env i c t)
    intro _ u
    apply receiving (SearchEffects.HookFlow.list_effect (input_effect env) c.args u)
    intros
    rfl
  | _ => rfl

def call (env : Context) (c : Call) : ResultCode V :=
  (request env c).bind fun r =>
    Flow.SortSchedule.invoke (methods env) (resolvedOps env) r budget

theorem call_effect (env c h) : effect (call env c) h = c.eval env h := by
  rw [call,Call.eval]
  apply receiving (requested env c h)
  intro r t
  exact Flow.Linear.effect_of_implements
    (Flow.SortSchedule.invoke_iff (models env NumberText.render) r budget) t

theorem invoked {env c h a t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call env c) h)
      (Flow.VM.start (.done a) t) ↔ Invoked env h c (a,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]

def result (env : Context) (c : Call) : Code V :=
  (call env c).bind fun
  | .normal v => .done v
  | _ => .blocked "unexpected sort exception"

theorem result_effect (env c h) : effect (result env c) h = normal env h c := by
  rw [result,normal]
  apply receiving (call_effect env c h)
  intro status _
  cases status <;> rfl

end JsProof.Test262.SortScripts.SortFlow
