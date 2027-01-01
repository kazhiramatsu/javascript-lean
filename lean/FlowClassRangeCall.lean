import FlowClassRangeInput

/-! Prepare a request with explicit receiver and arguments, then
    return a tagged completion on the actual final heap. -/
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

def receiver (i : ObjectId) (c : Call) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some a => input a

theorem receiver_effect (i c h) : effect (receiver i c) h = c.receiver h i := by
  rw [receiver,Call.receiver]
  cases c.explicit with
  | none => rfl
  | some a => exact input_effect a h

def request (c : Call) : Code ArrayRange.Request :=
  (input c.holder).bind fun
  | .object i =>
    (HookFlow.load i (key c.method)).bind fun
    | .normal (.object fn) =>
      insist (decide (fn = slot c.method)) <|
      (receiver i c).bind fun self =>
      (Flow.Events.compile input c.args).bind fun args =>
        .done ⟨c.method,self,args⟩
    | _ => .blocked "method lookup failed"
  | _ => .blocked "invalid method holder"

theorem request_effect (c h) : effect (request c) h = c.request h := by
  rw [request,Call.request]
  apply receiving (input_effect c.holder h)
  intro holder ready
  cases holder with
  | object i =>
    apply receiving (HookFlow.load_effect i (key c.method) ready)
    intro result t
    rcases result with (_|fn|_)|_|_ <;> try rfl
    apply EditScripts.EditFlow.require
    intro _
    apply receiving (receiver_effect i c t)
    intro _ u
    apply receiving (HookFlow.list_effect input_effect c.args u)
    intros
    rfl
  | _ => rfl

def call (c : Call) : Code (Objects.Completion V) :=
  (request c).bind fun r => Flow.RangeSchedule.invoke methods r budget

theorem call_effect (c h) : effect (call c) h = c.eval h := by
  rw [call,Call.eval]
  apply receiving (request_effect c h)
  intro r t
  exact Flow.Linear.effect_of_implements (Flow.RangeSchedule.invoke_iff models r budget) t

theorem invocation {h c a t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call c) h) (Flow.VM.start (.done a) t) ↔
      Invoked h c (a,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]


theorem success {h c v t} (ran : Runs machine (call c) h (.normal v) t) :
    ∃ r before p ready, Runs machine (request c) h r before ∧
      Runs machine (Flow.RangeSchedule.prepare methods r) before (.normal p) ready ∧
      p.script.length ≤ budget ∧ v = p.answer ∧
      Runs machine (Flow.RangeSchedule.walk methods p.script) ready (.normal ()) t := by
  obtain ⟨r,before,p,ready,req,setup,room,result,done⟩ :=
    (invocation.mp (Flow.VM.execution_iff.mpr ran)).actions
  exact ⟨r,before,p,ready,by rw [Flow.Linear.runs_iff,request_effect]; exact req,
    (Flow.RangeSchedule.prepare_iff models r).mpr setup,room,result,
    (Flow.RangeSchedule.steps models).mpr done⟩

theorem interruption {h c t} {status : Objects.Completion V} (abrupt : ∀ v, status ≠ .normal v) :
    Runs machine (call c) h status t ↔
      ∃ r before, Runs machine (request c) h r before ∧
        Flow.RangeSchedule.Failed machine methods r budget before status t := by
  rw [call,Runs.bind_iff]
  exact ⟨fun ⟨r,x,req,ran⟩ => ⟨r,x,req,(Flow.RangeSchedule.abrupt models abrupt).mp ran⟩,
    fun ⟨r,x,req,failure⟩ => ⟨r,x,req,(Flow.RangeSchedule.abrupt models abrupt).mpr failure⟩⟩

def result (c : Call) : Code V :=
  (call c).bind fun
  | .normal v => .done v
  | _ => .blocked "unexpected range operation exception"

theorem result_effect (c h) : effect (result c) h = normal h c := by
  rw [result,normal]
  apply receiving (call_effect c h)
  intro status _
  cases status <;> rfl

end JsProof.Test262.RangeScripts.RangeFlow
