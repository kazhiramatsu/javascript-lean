import FlowModuleSpaceReaction
import Test262ModuleImportSpaceReplay

/-!
A successful comparison carries one common graph, callback run, and
observation count. Observed assertion failures have their own trace
and retain the prefix on which all earlier checks succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleSpaceComposition
open ModuleImportSpace (Engine Reaction Report Request Goal Evidence observer)
open ModuleNamespace (Action Term Assertion World)
open ModuleLocals (query after_query query_eq record)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def Trace (r : Request) (out : Evidence) : Prop :=
  ∃ before graph,
    Flow.VM.Trace expansion (Flow.VM.start (prepare r) {locals := []}) (Flow.VM.start (.done ()) before) ∧
    ModuleNamespaceComposition.Evaluated r.deps r.program.specifier graph ∧
    ModuleNamespace.has r.db r.program.specifier (.name "then") = some false ∧
    Delivered r before graph out

variable {r : Request} {out : Evidence} {g : Goal} {files : List Modules.File} {n : Nat}

theorem trace_iff : Trace r out ↔ ModuleImportSpace.Executes r out := by
  constructor
  · rintro ⟨before,graph,pre,loaded,key,delivered⟩
    obtain ⟨callback,report⟩ := delivery.mp delivered
    obtain ⟨⟨s,entered,body⟩,positive⟩ := callback_iff.mp callback
    exact ⟨key,⟨before,graph,s,prepare_iff.mp (Flow.VM.execution_iff.mp pre),
      (ModulePrograms.evaluated_iff _).mp loaded,entered,body⟩,positive,report,delivered.report⟩
  · intro run
    obtain ⟨before,graph,s,pre,loaded,entered,body⟩ := run.continuation
    exact ⟨before,graph,Flow.VM.execution_iff.mpr (prepare_iff.mpr pre),
      (ModulePrograms.evaluated_iff _).mpr loaded,run.notThenable,delivery.mpr
        ⟨callback_iff.mpr ⟨⟨s,entered,body⟩,run.observed⟩,run.scheduled⟩⟩

theorem Trace.unique {other : Evidence} (a : Trace r out) (b : Trace r other) : out = other :=
  (trace_iff.mp a).unique (trace_iff.mp b)

theorem Trace.failure (h : Trace r out) (failed : out.passed = false) :
    out.report.notice = ModuleDynamic.assertionFailed ∧
    ∃ s before check mid, r.program.body = before ++ [.observe check] ∧
      Runs machine (body r before) s true mid ∧ Runs machine (judge r check) mid false mid ∧
      out.after = {mid with checks := mid.checks+1} := by
  have run := trace_iff.mp h
  obtain ⟨_,_,s,_,_,_,last⟩ := run.continuation
  rw [failed] at last
  exact ⟨run.finalState.notified.trans (congrArg ModuleImportSpace.result failed),s,
    last_check (body_iff.mpr last)⟩

def Pass (g : Goal) (files : List Modules.File) : Prop :=
  ∃ r out, ModuleImportSpace.Reads g files r ∧ Trace r out ∧ out.passed = true

def Observes (g : Goal) (files : List Modules.File) (n : Nat) : Prop :=
  ∃ r out, ModuleImportSpace.Reads g files r ∧ Trace r out ∧ out.passed = true ∧ out.after.checks = n

theorem pass_iff : Pass g files ↔ ModuleImportSpace.Pass g files := by
  constructor
  · rintro ⟨r,out,read,trace,ok⟩
    have run := trace_iff.mp trace
    obtain ⟨_,_,s,_,_,_,last⟩ := run.continuation
    rw [ok] at last
    exact ⟨r,out,read,run,ok,run.finalState.notified.trans (congrArg ModuleImportSpace.result ok),
      run.finalState.quiet,s,ModuleImportSpace.checked last⟩
  · rintro ⟨r,out,read,run,ok,_⟩
    exact ⟨r,out,read,trace_iff.mpr run,ok⟩

theorem observes_iff : Observes g files n ↔ ModuleImportSpace.Observes g files n := by
  constructor
  · rintro ⟨r,out,read,trace,ok,num⟩
    exact ⟨pass_iff.mp ⟨r,out,read,trace,ok⟩,r,out,read,trace_iff.mp trace,ok,num⟩
  · rintro ⟨_,r,out,read,run,ok,num⟩
    exact ⟨r,out,read,trace_iff.mpr run,ok,num⟩

theorem fromCount_sound {ts : ModuleImportSpace.Tokens}
    (tokens : ModuleImportSpace.scanned g files = some ts)
    (ok : ModuleImportSpace.fromCount g files ts n = true) : Observes g files n :=
  observes_iff.mpr (ModuleImportSpace.fromCount_sound tokens ok)

theorem fromCount_both {ts : ModuleImportSpace.Tokens}
    (tokens : ModuleImportSpace.scanned (.script false) files = some ts)
    (ordinary : ModuleImportSpace.fromCount (.script false) files ts n = true)
    (strictMode : ModuleImportSpace.fromCount (.script true) files ts n = true) :
    ∀ b, Observes (.script b) files n :=
  fun b => observes_iff.mpr (ModuleImportSpace.fromCount_both tokens ordinary strictMode b)

end JsProof.Test262.ModuleSpaceComposition
