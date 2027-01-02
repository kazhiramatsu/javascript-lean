import JModelArraySpeciesRun

/-! Fold verification into the same VM run. The result records the
descriptor interpreter's local state and the actual post-probe nodes.
The surrounding realm keeps its own bindings throughout the probe. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesScripts (initial)
open Test262.SpeciesProperties (project verification)
variable {strict : Bool} {name : String} {p : Property} {h t : Realm}
  {finalStore : Store} {cmd : Code Unit}

def inspect (strict : Bool) (name : String) (p : Property) : Code Store :=
  .read fun h =>
  (frame (project h).extra (Descriptors.checked strict true (verification name p))).bind fun r =>
    .read fun t => .done ⟨t.nodes,r.2⟩

theorem inspect_iff : Runs machine (inspect strict name p) h finalStore t ↔
    Probe strict h name p finalStore ∧ t = {h with nodes := finalStore.nodes} := by
  rw [inspect,Runs.read_iff,Runs.bind_iff,Probe,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟨⟩,slots⟩,u,probe,last⟩
    obtain ⟨extra,actual⟩ := (frame_iff (sys:=Flow.plain Descriptors.expansion)).mp probe
    rw [Runs.read_iff,Runs.done_iff] at last
    obtain ⟨rfl,rfl⟩ := last
    refine ⟨actual,?_⟩
    change u = (⟨u.nodes,h.extra⟩ : Realm)
    rw [extra]
  · rintro ⟨actual,rfl⟩
    exact ⟨((),finalStore.extra),{h with nodes := finalStore.nodes},
      (frame_iff (sys:=Flow.plain Descriptors.expansion)).mpr ⟨rfl,actual⟩,.read .done⟩

def verify (cmd : Code Unit) (strict : Bool) (name : String) (p : Property) : Code Store :=
  cmd.bind fun _ => inspect strict name p

def Checked (cmd : Code Unit) (strict : Bool) (name : String) (p : Property) (finalStore : Store) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (verify cmd strict name p) initial)
    (Flow.VM.start (.done finalStore) t)

theorem stages : Checked cmd strict name p finalStore ↔
    ∃ h, Runs machine cmd initial () h ∧ Probe strict h name p finalStore := by
  constructor
  · rintro ⟨t,proof⟩
    obtain ⟨⟨⟩,h,pre,post⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp proof)
    exact ⟨h,pre,(inspect_iff.mp post).1⟩
  · rintro ⟨h,pre,post⟩
    exact ⟨_,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨(),h,pre,inspect_iff.mpr ⟨post,rfl⟩⟩)⟩

theorem same_post {other : Store} (a : Checked cmd strict name p finalStore)
    (b : Checked cmd strict name p other) : finalStore = other := by
  obtain ⟨_,left⟩ := a
  obtain ⟨_,right⟩ := b
  exact congrArg Prod.fst (Option.some.inj ((Flow.Linear.trace_iff.mp left).symm.trans
    (Flow.Linear.trace_iff.mp right)))

theorem recheck {other : Bool} (ok : Checked cmd strict name p finalStore) :
    Checked cmd other name p finalStore := by
  obtain ⟨h,before,probe⟩ := stages.mp ok
  exact stages.mpr ⟨h,before,observed.mpr (observed.mp probe)⟩

end JsProof.JSCert.Registered.SpeciesPropertyVM
