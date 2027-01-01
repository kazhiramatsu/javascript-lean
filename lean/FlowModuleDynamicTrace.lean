import FlowModuleDynamicDrive

/-! The terminal check proves every delivered capability and report,
    including the optional outer promise. Negative probes use the same
    machine and must reach a rejected harness callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDynamicComposition
open ModuleDynamic (State Scheduler Frame Reaction Cause layout returned assertionFailed)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleDynamic (Delivered observed settled)

variable {p : ModuleDynamic.Program} {c : Cause} {early b : Bool} {first t : State}
  {jobs : List Job}

theorem settle_test {i : Nat} {out : Async.Outcome}
    (hit : t.engine.lookup i = some (.settled out)) : settled t i out = true := by
  rw [settled,hit]
  exact decide_eq_true rfl

theorem observed_iff : observed p c true t = true ↔ Delivered p c t := by
  refine ⟨ModuleDynamic.delivered,fun h => ?_⟩
  simp only [observed,Bool.and_eq_true_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true h.assertion,decide_eq_true h.reports⟩,
    decide_eq_true h.suspensions⟩,List.isEmpty_iff.mpr h.handled⟩,settle_test h.source⟩,
    settle_test h.watched⟩,settle_test h.caught⟩,settle_test h.reported⟩,?_⟩
  cases fr : p.frame with
  | inside a b => exact settle_test (h.outer a b fr)
  | _ => rfl

def Trace (p : ModuleDynamic.Program) (c : Cause) (early b : Bool) (first : State)
    (jobs : List Job) (t : State) : Prop :=
  LinearJobs.Trace (processor p c) (launch p c early) (observed p c b)
    (initial {}) first jobs t

def Success (p : ModuleDynamic.Program) (c : Cause) (early : Bool) (t : State) : Prop :=
  ∃ first jobs, Trace p c early true first jobs t

theorem trace_iff : Trace p c early b first jobs t ↔
    ModuleDynamic.start p c early = some first ∧
      Reactions.Runs (engine p c) first jobs t ∧ observed p c b t = true := by
  rw [Trace,LinearJobs.trace_iff,launch_iff]
  rfl

theorem success_iff : Success p c early t ↔ ModuleDynamic.Success p c early t := by
  constructor
  · rintro ⟨first,jobs,trace⟩
    obtain ⟨start,steps,result⟩ := trace_iff.mp trace
    exact ⟨⟨first,start,drives steps⟩,observed_iff.mp result⟩
  · rintro ⟨⟨first,start,steps⟩,result⟩
    obtain ⟨jobs,ran⟩ := history steps
    exact ⟨first,jobs,trace_iff.mpr ⟨start,ran,observed_iff.mpr result⟩⟩

theorem Trace.replay (run : Trace p c early b first jobs t) (fuel : Nat) :
    ModuleDynamic.run p c fuel first = some t ↔ jobs.length < fuel :=
  budget (trace_iff.mp run).2.1 fuel

theorem Trace.unique {candidate : Bool} {other : List Job} {next u : State}
    (a : Trace p c early b first jobs t) (d : Trace p c early candidate next other u) :
    first = next ∧ jobs = other ∧ t = u := LinearJobs.Trace.unique a d

theorem Trace.failed (run : Trace p c early false first jobs t) :
    t.assertions = [(c.reason,false)] ∧ t.reports = [assertionFailed] ∧ ¬ Delivered p c t := by
  have results := (trace_iff.mp run).2.2
  simp only [observed,Bool.and_eq_true_iff] at results
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := results
  have report : t.reports = [assertionFailed] := of_decide_eq_true b
  exact ⟨of_decide_eq_true a,report,fun h => by cases report.symm.trans h.reports⟩

theorem bounded : ModuleDynamic.accepts p c b early = true ↔
    ∃ first jobs last, Trace p c early b first jobs last ∧ jobs.length < 5 := by
  rw [ModuleDynamic.accepts]
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i last done
      obtain ⟨start,begins,ran⟩ := Objects.Assign.bind_some_iff.mp done
      obtain ⟨js,steps⟩ := history (ModuleDynamic.driven ran)
      exact ⟨start,js,last,trace_iff.mpr ⟨begins,steps,ok⟩,(budget steps 5).mp ran⟩
  · rintro ⟨start,js,last,ran,len⟩
    obtain ⟨begins,steps,ok⟩ := trace_iff.mp ran
    have done := Objects.Assign.bind_some_iff.mpr ⟨start,begins,(budget steps 5).mpr len⟩
    rw [Option.bind_eq_bind,done]
    exact ok

end JsProof.Test262.ModuleDynamicComposition
