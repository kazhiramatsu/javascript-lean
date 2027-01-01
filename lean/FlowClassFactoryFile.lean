import FlowClassFactoryReady
import FlowClassFactoryCommand

/-!
The same trace characterizes both single- and multi-realm factory files.
The host restriction to fresh disjoint realms remains part of the model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {p : Factory.Program} {t u : World} {events other : List Event}

def program (p : Factory.Program) : Task (List Event) :=
  (prepare p).bind fun _ => sequence p.commands

def Execution (p : Factory.Program) (events : List Event) (t : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) {}) (Flow.VM.start (.done events) t)

theorem execution_iff : Execution p events t ↔
    ∃ mid, p.Ready mid ∧ Factory.Completes mid p.commands events t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨pair,mid,init,rest⟩
    exact ⟨mid,ready_iff.mp ⟨pair,init⟩,sequence_iff.mp rest⟩
  · rintro ⟨mid,init,rest⟩
    obtain ⟨pair,first⟩ := ready_iff.mpr init
    exact ⟨pair,mid,first,sequence_iff.mpr rest⟩

theorem owners (ran : Execution p events t) : ∃ first second w,
    Runs machine (prepare p) {} (first,second) w ∧ Evaluates w p.commands events t ∧
    first < second ∧ lookup first t.origins = some p.first.domain ∧
    lookup second t.origins = some p.second.domain := by
  obtain ⟨_,init,exec⟩ := execution_iff.mp ran
  obtain ⟨⟨_,_⟩,pair⟩ := ready_iff.mpr init
  exact ⟨_,_,_,pair,evaluates_iff.mpr exec,by rw [exec.domains.1]; exact distinct pair⟩

theorem unique (a : Execution p events t) (b : Execution p other u) :
    events = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem count (a : Execution p events t) : events.length = p.commands.length := by
  obtain ⟨_,_,rest⟩ := execution_iff.mp a
  exact Flow.Events.length (sequence_iff.mpr rest)

def Success (p : Factory.Program) : Prop := ∃ events t, Execution p events t

theorem success_iff : Success p ↔ p.success := by
  constructor
  · rintro ⟨events,t,exec⟩
    obtain ⟨mid,a,b⟩ := execution_iff.mp exec
    exact ⟨mid,events,t,a,b⟩
  · rintro ⟨mid,events,t,a,b⟩
    exact ⟨events,t,execution_iff.mpr ⟨mid,a,b⟩⟩

def Pass (realms strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Factory.lexAll strict effective ts ∧
    Factory.parse ts = some p ∧ p.valid = true ∧ p.realms = realms ∧ Success p

theorem pass_iff {realms strict effective} :
    Pass realms strict effective ↔ Factory.Pass realms strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,valid,scope,ok⟩
    exact ⟨_,_,lex,parsed,valid,scope,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,valid,scope,ok⟩
    exact ⟨_,_,lex,parsed,valid,scope,success_iff.mpr ok⟩

end JsProof.Test262.Classes.FactoryFlow
