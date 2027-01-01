import FlowModuleJobsStart
import Test262ModuleJobs

/-! Join registration, resumption and observation on a single driver
trace. The loop returns its actual list of sampled promise identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleJobsComposition
open ModuleAsync (World V Outcome normal)
open ModuleAsyncComposition (Task Command started attach suspend)
open Flow.Linear (effect store expansion machine)
open Flow (Runs)

def race (f : ModuleJobs.Race) (fuel : Nat) : Command :=
  (launch f).bind fun _ => Flow.Series.compile (perform fuel) f.body

def replacement (p : ModuleJobs.Replacement) (bounds : List Nat) :
    ModuleAsyncComposition.Task (List ModuleJobs.Sample) :=
  (seed p).bind fun _ => (loop p.slot bounds).bind fun samples =>
    (observe p.comparisons).bind fun _ => .done samples

def Raced (f : ModuleJobs.Race) (s : World) :=
  ∃ n, Flow.VM.Trace expansion (Flow.VM.start (race f n) (ModuleAsync.initial {}))
    (Flow.VM.start (.done ()) s)

def Replaced (p : ModuleJobs.Replacement) (samples : List ModuleJobs.Sample) (s : World) :=
  ∃ bounds, Flow.VM.Trace expansion (Flow.VM.start (replacement p bounds) (initial p))
    (Flow.VM.start (.done samples) s)

def Driver : ModuleJobs.Program → World → Prop
  | .race f => Raced f
  | .loop p => fun s => ∃ samples, Replaced p samples s

variable {f : ModuleJobs.Race} {p : ModuleJobs.Replacement}
  {samples : List ModuleJobs.Sample} {s : World}

theorem raced_iff : Raced f s ↔ ModuleJobs.Executed (.race f) s := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨⟨⟩,u,ready,body⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    rw [Flow.Linear.store_iff,launch_eq] at ready
    exact .race ready (actions_iff.mp ⟨n,Flow.VM.execution_iff.mpr body⟩)
  · intro h
    cases h with
    | race ready body =>
      obtain ⟨n,run⟩ := actions_iff.mpr body
      exact ⟨n,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
        ⟨(),_,Flow.Linear.store_iff.mpr ((launch_eq f).trans ready),Flow.VM.execution_iff.mp run⟩)⟩

theorem replaced_iff : Replaced p samples s ↔ ∃ u v,
    ModuleJobs.seed p = some u ∧ Loop p.slot u samples v ∧
      ModuleJobs.observe p.comparisons v = some s := by
  constructor
  · rintro ⟨bounds,run⟩
    obtain ⟨⟨⟩,u,ready,body⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨seen,v,steps,tail⟩ := Runs.bind_iff.mp body
    obtain ⟨⟨⟩,_,checked,last⟩ := Runs.bind_iff.mp tail
    cases last
    rw [Flow.Linear.store_iff,seed_eq] at ready
    rw [Flow.Linear.store_iff,observe_eq] at checked
    exact ⟨u,v,ready,⟨bounds,Flow.VM.execution_iff.mpr steps⟩,checked⟩
  · rintro ⟨u,v,ready,⟨bounds,run⟩,checked⟩
    exact ⟨bounds,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨(),u,Flow.Linear.store_iff.mpr ((seed_eq p).trans ready),Runs.bind_iff.mpr
        ⟨samples,v,Flow.VM.execution_iff.mp run,Runs.bind_iff.mpr
          ⟨(),s,Flow.Linear.store_iff.mpr ((observe_eq ..).trans checked),.done⟩⟩⟩)⟩

theorem driver_iff {q : ModuleJobs.Program} : Driver q s ↔ ModuleJobs.Executed q s := by
  cases q with
  | race => exact raced_iff
  | loop p =>
    constructor
    · rintro ⟨seen,h⟩
      obtain ⟨u,v,ready,steps,read⟩ := replaced_iff.mp h
      obtain ⟨all,log,host⟩ := ModuleJobs.observations read
      exact .loop ready (loop_iff.mp steps) all read log host
    · intro h
      cases h with
      | loop ready steps _ read _ _ => exact ⟨_,replaced_iff.mpr ⟨_,_,ready,loop_iff.mpr steps,read⟩⟩

theorem Replaced.exit (h : Replaced p samples s) :
    ∃ (xs : List Nat) (last : Nat), samples = xs.map (fun id => (id,true)) ++ [(last,false)] ∧
      p.comparisons.all (ModuleJobs.matchesLog s.log) = true := by
  obtain ⟨_,_,_,steps,read⟩ := replaced_iff.mp h
  obtain ⟨xs,last,eq⟩ := (loop_iff.mp steps).exits
  obtain ⟨all,log,_⟩ := ModuleJobs.observations read
  exact ⟨xs,last,eq,by rw [log]; exact all⟩

end JsProof.Test262.ModuleJobsComposition
