import FlowClassEditHooks
import Test262Edit

/-! Look up the actual method on the holder, then evaluate the explicit
    receiver and every argument in order before the primitive call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

theorem require {A : Type} {p : Prop} [Decidable p] {x : Code A} {h f}
    (next : p → effect x h = f) :
    effect (insist (decide p) x) h = (do guard p; f) := by
  by_cases ok : p
  · unfold guard
    rw [decide_eq_true ok,ite_eq_left ok]
    exact next ok
  unfold guard
  rw [decide_eq_false ok,ite_eq_right ok]
  rfl

def receiver (i : ObjectId) (c : Call) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some a => HookFlow.input a

theorem receiver_effect (i c h) : effect (receiver i c) h = c.receiver h i := by
  rw [receiver,Call.receiver]
  cases c.explicit with
  | none => rfl
  | some a => exact HookFlow.input_effect a h

def request (c : Call) : Code ArrayUpdate.Request :=
  (HookFlow.input c.holder).bind fun
  | .object i =>
    (HookFlow.load i (key c.method)).bind fun
    | .normal (.object fn) =>
      insist (decide (fn = slot c.method)) <|
      (receiver i c).bind fun self =>
      (Flow.Events.compile HookFlow.input c.args).bind fun args =>
        .done ⟨c.method,self,args⟩
    | _ => .blocked "method lookup failed"
  | _ => .blocked "invalid method holder"

theorem request_effect (c h) : effect (request c) h = c.request h := by
  rw [request,Call.request]
  apply receiving (HookFlow.input_effect c.holder h)
  intro holder ready
  cases holder with
  | object i =>
    apply receiving (HookFlow.load_effect i (key c.method) ready)
    intro result t
    rcases result with (_|fn|_)|_|_ <;> try rfl
    apply require
    intro _
    apply receiving (receiver_effect i c t)
    intro _ u
    apply receiving (HookFlow.list_effect HookFlow.input_effect c.args u)
    intros
    rfl
  | _ => rfl

def call (c : Call) : ResultCode V :=
  (request c).bind fun r => Flow.EditSchedule.invoke methods r budget

theorem call_effect (c h) : effect (call c) h = c.eval h := by
  rw [call,Call.eval]
  apply receiving (request_effect c h)
  intro r t
  exact Flow.Linear.effect_of_implements (Flow.EditSchedule.invoke_iff models r budget) t

theorem invocation {h c a t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call c) h) (Flow.VM.start (.done a) t) ↔
      Invoked h c (a,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]

theorem success {h c v t} (ran : Runs machine (call c) h (.normal v) t) :
    ∃ r before p ready, Runs machine (request c) h r before ∧
      Runs machine (Flow.EditSchedule.plan methods r) before (.normal p) ready ∧
      p.script.length ≤ budget ∧ v = p.answer ∧
      Runs machine (Flow.EditSchedule.walk methods p.script) ready ⟨.normal (),t,p.script⟩ t := by
  obtain ⟨r,before,p,ready,req,setup,room,result,done⟩ :=
    (invocation.mp (Flow.VM.execution_iff.mpr ran)).actions
  exact ⟨r,before,p,ready,by rw [Flow.Linear.runs_iff,request_effect]; exact req,
    (Flow.EditSchedule.plan_iff models _).mpr setup,room,result,
    Flow.EditSchedule.forward models done⟩

end JsProof.Test262.EditScripts.EditFlow
