import FlowAsyncEvalParamsJobs
import Test262AsyncEvalParamsContract

/-! Connect the exact store delivered by parameter initialization with
the eager or delayed probes and with the resulting queue history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEvalParamsComposition
open Flow.Linear (Code effect fetch)
open AsyncEvalParams (Global Store Attempt Route Observation)

abbrev State := AsyncEvalParams.World
abbrev Jobs := List AsyncEvalParams.Job

structure Trace (p : Source) (old : Global) (c : Channel) (h : Store)
    (s : State) (jobs : Jobs) (t : State) : Prop where
  evaluated : Activated p old c h
  delivered : Delivery c s jobs t

def Success (p : Source) (old : Global) :=
  ∃ c h s jobs t, Trace p old c h s jobs t

variable {p : Source} {old : Global} {c : Channel} {h : Store}
  {s t : State} {jobs : Jobs}

theorem Activated.route (hit : Activated p old c h) :
    p.evaluate old = some c.route := by
  obtain ⟨out,run,ready,_⟩ := activated_iff.mp hit
  rw [AsyncEvalParams.Program.evaluate,run]
  change p.observe old out = _
  rw [← schedule_eq,ready]; rfl

theorem reconstruct {r : Route} (hit : p.evaluate old = some r) :
    ∃ c h, Activated p old c h ∧ c.route = r := by
  rw [AsyncEvalParams.Program.evaluate] at hit
  cases run : p.target.run old with
  | none => rw [run] at hit; cases hit
  | some out =>
    rw [run] at hit
    change p.observe old out = some r at hit
    rw [← schedule_eq] at hit
    cases plan : schedule p old out with
    | none => rw [plan] at hit; cases hit
    | some c =>
      rw [plan] at hit
      exact ⟨c,out.state,activated_iff.mpr ⟨out,run,plan,rfl⟩,Option.some.inj hit⟩

theorem success_iff : Success p old ↔ p.Succeeds old := by
  constructor
  · rintro ⟨c,h,s,jobs,t,run⟩
    exact ⟨c.route,run.evaluated.route,s,jobs,t,delivery_iff.mp run.delivered⟩
  · rintro ⟨r,hit,s,jobs,t,run⟩
    obtain ⟨c,h,start,rfl⟩ := reconstruct hit
    exact ⟨c,h,s,jobs,t,start,delivery_iff.mpr run⟩

theorem Trace.effects (run : Trace p old c h s jobs t) :
    ∃ d, AsyncEvalParams.Evidence p d ∧ h.global = old ∧ h.locals = [] ∧
      h.events = p.target.eventsBefore d.name ++
        (if p.target.generator then [.syntaxError] else [.syntaxError,.settle true]) ∧
      jobs = p.client.jobs ∧ AsyncEvalParams.Delivered p.client s t := by
  have success := (success_iff (p := p) (old := old)).mp ⟨c,h,s,jobs,t,run⟩
  obtain ⟨d,evidence⟩ := ((p.succeeds_iff old).mp success).evidence
  obtain ⟨out,hit,_,state⟩ := activated_iff.mp run.evaluated
  obtain ⟨r,effect⟩ := evidence.effects old
  have eq : out = r := Option.some.inj (hit.symm.trans effect.issued)
  have channel : c.route = p.client.path :=
    Option.some.inj (run.evaluated.route.symm.trans effect.resolved)
  have executed := delivery_iff.mp run.delivered
  rw [channel] at executed
  obtain ⟨u,v,other⟩ := evidence.jobs
  obtain ⟨rfl,rfl,rfl⟩ := executed.deterministic other.execution
  rw [state,eq]
  exact ⟨d,evidence,effect.global,effect.writes,effect.events,rfl,other⟩

end JsProof.Test262.AsyncEvalParamsComposition
