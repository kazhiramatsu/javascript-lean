import FlowClassStringEntranceObserve
import FlowClassStringStatement

/-! Read the callee and Function.prototype.call before evaluating the receiver and each argument. The omitted pattern justifies the same guard in either dispatch edition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringEntrance.EntranceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch Confirms)
open Strings.Entrance (Result Failure)
open StringScripts (World operations)
open StringScripts.StringFlow (V Code methods models operand operand_effect arguments_effect harness)
open StringGuard.GuardFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (start start_iff)

def convert (m : Method) (v : V) (args : List V) (e : Expected) : Code Unit :=
  fetch (m.form args) fun form => stopped v form e

theorem convert_iff {m v args e h t} :
    Runs machine (convert m v args e) h () t ↔
      ∃ form error, m.form args = some form ∧ Gated h v m ∧
        Strings.Entrance.Stopped operations h v form error t ∧ Observed t error e := by
  rw [convert,Flow.Linear.runs_iff,Flow.Linear.lookup,Option.bind_eq_bind,Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨form,actual,result⟩
    obtain ⟨error,failed,observed⟩ := stopped_iff.mp (Flow.Linear.runs_iff.mpr result)
    exact ⟨form,error,actual,gated ..,failed,observed⟩
  rintro ⟨form,error,actual,_,failed,observed⟩
  exact ⟨form,actual,Flow.Linear.runs_iff.mp (stopped_iff.mpr ⟨error,failed,observed⟩)⟩

def action (m : Method) (a : Action) : Code Unit :=
  (resolve m.target).bind fun _ => (operand a.receiver).bind fun v =>
    (Flow.Events.compile operand a.args).bind fun vs => convert m v vs a.expected

theorem action_iff {m a h w} : Runs machine (action m a) h () w ↔ Step h m a w := by
  rw [action,Runs.bind_iff]
  constructor
  · rintro ⟨_,s,lookup,invoke⟩
    obtain ⟨found,rfl⟩ := resolve_iff.mp lookup
    obtain ⟨v,t,first,later⟩ := Flow.Linear.joined.mp invoke
    obtain ⟨vs,u,rest,convert⟩ := Flow.Linear.joined.mp later
    rw [operand_effect] at first
    rw [arguments_effect] at rest
    obtain ⟨form,error,actual,gate,failed,observed⟩ := convert_iff.mp convert
    exact ⟨found,v,t,vs,u,form,error,first,StringScripts.arguments_iff.mp rest,actual,gate,
      failed,observed⟩
  rintro ⟨found,v,t,vs,u,form,error,first,rest,actual,gate,failed,observed⟩
  refine ⟨_,_,resolve_iff.mpr ⟨found,rfl⟩,Flow.Linear.joined.mpr ⟨v,t,?_,
    Flow.Linear.joined.mpr ⟨vs,u,?_,convert_iff.mpr ⟨form,error,actual,gate,failed,observed⟩⟩⟩⟩
  · rw [operand_effect];exact first
  · rw [arguments_effect];exact StringScripts.arguments_iff.mpr rest

end JsProof.Test262.StringEntrance.EntranceFlow
