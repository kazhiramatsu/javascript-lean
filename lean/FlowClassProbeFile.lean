import FlowClassProbeTrial

/-! Each probe starts on the same specified fresh realm. The VM log
    contains one complete final store per probe, including verification. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentProbes.ProbeFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements isolate)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Code)

def record (strict helper : Bool) (p : Probe) : Flow.Linear.Code Unit Store :=
  (isolate initial (trial strict helper p)).bind fun result =>
  insist result.1 (.done result.2)

theorem record_iff {strict helper p t} :
    Runs machine (record strict helper p) () t () ↔
    Runs machine (trial strict helper p) initial true t := by
  rw [record,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨ok,h⟩,⟨⟩,trial,done⟩
    obtain ⟨eq,stop⟩ := Flow.Linear.insisting.mp done
    cases eq
    cases stop
    exact (Flow.Linear.isolate_iff.mp trial).1
  · exact fun ran => ⟨(true,t),(),Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩,.done⟩

def compile (strict helper : Bool) := Flow.Events.compile (record strict helper)

def Traced (strict helper : Bool) (ps : Program) (log : List Store) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile strict helper ps) ())
    (Flow.VM.start (.done log) ())

theorem length {strict helper ps log} (ran : Traced strict helper ps log) :
    log.length = ps.length :=
  Flow.Events.length (Flow.VM.execution_iff.mp ran)

theorem checked_iff {strict helper ps} :
    (∃ log, Traced strict helper ps log) ↔ Checked strict helper ps := by
  constructor
  · rintro ⟨log,trace⟩
    have run := Flow.VM.execution_iff.mp trace
    clear trace
    induction ps generalizing log with
    | nil => exact .done
    | cons p ps ih =>
      obtain ⟨t,⟨⟩,tail,one,more,_⟩ := Flow.Events.cons.mp run
      exact .more (trial_iff.mp ⟨t,record_iff.mp one⟩) (ih tail more)
  · intro checked
    induction checked with
    | done => exact ⟨[],Flow.VM.execution_iff.mpr .done⟩
    | more first _ ih =>
      obtain ⟨t,ran⟩ := trial_iff.mpr first
      obtain ⟨tail,more⟩ := ih
      exact ⟨t::tail,Flow.VM.execution_iff.mpr (Flow.Events.cons.mpr
        ⟨t,(),tail,record_iff.mpr ran,Flow.VM.execution_iff.mp more,rfl⟩)⟩

theorem appended {strict helper xs ys log} :
    Traced strict helper (xs ++ ys) log ↔
      ∃ a b, Traced strict helper xs a ∧ Traced strict helper ys b ∧ log = a ++ b := by
  constructor
  · intro ran
    obtain ⟨a,⟨⟩,b,first,last,eq⟩ := Flow.Events.trace_append.mp ran
    exact ⟨a,b,first,last,eq⟩
  · rintro ⟨a,b,first,last,eq⟩
    exact Flow.Events.trace_append.mpr ⟨a,(),b,first,last,eq⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ p.isEmpty = false ∧ ∃ log, Traced strict helper p log

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ArgumentProbes.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,ok,ran⟩
    exact ⟨ts,p,l,r,ok,checked_iff.mp ran⟩
  · rintro ⟨ts,p,l,r,ok,ran⟩
    exact ⟨ts,p,l,r,ok,checked_iff.mpr ran⟩

end JsProof.Test262.ArgumentProbes.ProbeFlow
