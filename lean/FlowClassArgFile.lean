import FlowClassArgLaunch

/-! A report retains each intermediate frame and the exact final
    store. The counter assignment runs in body mode and the postcondition
    runs in the caller's mode, even for a class method in a sloppy script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults.DefaultMapFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Focus Code Move frame focus chain step step_iff)

open ArgumentScripts.MapFlow (capture capture_bind)

def compile (strict : Bool) (p : Program) : Code Report :=
  let mode := p.target.bodyStrict strict
  (beginCall p).bind fun entry =>
  (capture (body mode (focus entry) p.body)).bind fun after =>
  insist (decide (DescriptorScripts.lookup after.heap p.counter = some (number 0))) <|
  (capture (step mode false (focus after) p.bump)).bind fun bumped =>
  (capture (step strict false (focus bumped) p.post)).bind fun last =>
  .done ⟨entry,after,bumped,last⟩

theorem run_iff {strict} {p : Program} (safe : p.safe = true) {r t} :
    Runs machine (compile strict p) DescriptorScripts.fresh r t ↔
    Completed p strict r ∧ r.final.heap = t := by
  rw [compile,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨entry,_,call,after⟩
    obtain ⟨started,rfl⟩ := (begin_iff safe).mp call
    obtain ⟨middle,actions,guarded⟩ := capture_bind.mp after
    rw [Flow.Linear.insisting,decide_eq_true_eq] at guarded
    obtain ⟨zero,tail⟩ := guarded
    obtain ⟨bumped,counter,more⟩ := capture_bind.mp tail
    obtain ⟨last,post,done⟩ := capture_bind.mp more
    cases done
    exact ⟨⟨started,body_iff.mp actions,zero,step_iff.mp counter,step_iff.mp post⟩,rfl⟩
  · rintro ⟨⟨started,actions,zero,counter,post⟩,rfl⟩
    refine ⟨_,_,(begin_iff safe).mpr ⟨started,rfl⟩,capture_bind.mpr
      ⟨_,body_iff.mpr actions,Flow.Linear.insisting.mpr ⟨decide_eq_true zero,?_⟩⟩⟩
    exact capture_bind.mpr ⟨_,step_iff.mpr counter,
      capture_bind.mpr ⟨_,step_iff.mpr post,.done⟩⟩

def Traced (strict : Bool) (p : Program) (r : Report) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile strict p) DescriptorScripts.fresh)
    (Flow.VM.start (.done r) r.final.heap)

theorem traced_iff {strict} {p : Program} (safe : p.safe = true) {r} :
    Traced strict p r ↔ Completed p strict r :=
  Flow.VM.execution_iff.trans ((run_iff safe).trans (and_iff_left rfl))

theorem effects {strict} {p : Program} (safe : p.safe = true) {r}
    (traced : Traced strict p r) :
    r.entry.links = [] ∧ r.final.links = [] ∧ r.final.id = r.entry.id ∧
      r.bumped.heap = DescriptorScripts.bindName r.body.heap p.counter (number 1) ∧
      r.final.heap = r.bumped.heap ∧ number p.expectedCount = number 1 := by
  have done := (traced_iff safe).mp traced
  exact ⟨done.unmapped.1,done.unmapped.2.2.2,done.identity,done.counted⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ p.safe = true ∧ ∃ r, Traced strict p r

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ArgumentDefaults.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,valid,safe,t,trace⟩
    exact ⟨ts,p,l,r,valid,safe,t,(traced_iff safe).mp trace⟩
  · rintro ⟨ts,p,l,r,valid,safe,t,completed⟩
    exact ⟨ts,p,l,r,valid,safe,t,(traced_iff safe).mpr completed⟩

end JsProof.Test262.ArgumentDefaults.DefaultMapFlow
