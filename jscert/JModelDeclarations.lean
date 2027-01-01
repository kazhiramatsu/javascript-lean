import JModelRequests
import JModelContexts
import FlowClassDefaultFile
import FlowClassExtendsFile
import FlowClassOverrideFile
import FlowClassStaticFile
import FlowClassScheduleFile
import FlowClassAsiFile
import FlowTemporalDayFile
import FlowTemporalMergeFile
import FlowTemporalChainFile
import FlowModuleSpaceFile
import FlowModuleDeferredFile
import FlowModuleDeferredGraphFile
import FlowAsyncGetterFile
import FlowAsyncConstructFile
import FlowAsyncReentryFile

/-!
Relate class construction, job dispatch and calendar updates to each
recognized Script. Resolve graph entries to the exact root name, retain
the dependency list, then run the profile on the same source graph.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem class_default :
    ClassDefault.Pass mode src ↔
      Accepted sys s ClassDefault.lexAll ClassDefault.parse mode src
        (fun p => ∃ t, ClassDefault.DefaultFlow.Executed ClassDefault.initial p.commands t) := by
  rw [← ClassDefault.DefaultFlow.pass_iff]
  exact execution

theorem class_extends :
    ClassExtends.Pass mode src ↔
      Accepted sys s ClassExtends.lexAll ClassExtends.parse mode src
        (fun p => ∃ t, ClassExtends.ExtendsFlow.Executed p t) := by
  rw [← ClassExtends.ExtendsFlow.pass_iff]
  exact execution

theorem class_override :
    ClassOverride.Pass mode src ↔
      Accepted sys s ClassOverride.lexAll ClassOverride.parse mode src
        (fun p => ∃ t, ClassOverride.OverrideFlow.Executed p t) := by
  rw [← ClassOverride.OverrideFlow.pass_iff]
  exact execution

theorem class_static {arrays} :
    ClassStatic.Pass arrays mode src ↔
      Accepted sys s ClassStatic.lexAll ClassStatic.parse mode src
        (fun p => ∃ t, p.ordered = arrays ∧ ClassStatic.StaticFlow.Executed p t) := by
  rw [← ClassStatic.StaticFlow.pass_iff]
  exact execution

theorem class_schedule {helpers} :
    ClassSchedule.Pass helpers mode src ↔
      Accepted sys s ClassSchedule.lexAll ClassSchedule.parse mode src
        (fun p => ∃ t, p.helper = helpers ∧ ClassSchedule.ScheduleFlow.Executed p t) := by
  rw [← ClassSchedule.ScheduleFlow.pass_iff]
  exact execution

theorem class_asi :
    ClassAsi.Pass mode src ↔
      Accepted sys s ClassAsi.lexAll ClassAsi.parse mode src
        (fun p => ∃ t, ClassAsi.AsiFlow.Executed p t) := by
  rw [← ClassAsi.AsiFlow.pass_iff]
  exact execution

theorem temporal_merge :
    TemporalMerge.Pass mode src ↔
      Accepted sys s TemporalMerge.lexAll TemporalMerge.parse mode src
        (TemporalMergeComposition.File mode) := by
  rw [accepted_iff, ← TemporalMergeComposition.pass_iff]
  rfl

theorem temporal_chain :
    TemporalChain.Pass mode src ↔
      Accepted sys s TemporalChain.lexAll TemporalChain.parse mode src
        (TemporalChainComposition.File mode) := by
  rw [accepted_iff, ← TemporalChainComposition.pass_iff]
  rfl

theorem async_construct :
    AsyncConstruct.Pass mode src ↔
      Accepted sys s AsyncConstruct.lexAll AsyncConstruct.parse mode src
        (fun p => (AsyncConstructComposition.implementation p).Passes) := by
  rw [accepted_iff, ← AsyncConstructComposition.pass_iff]
  rfl

theorem async_reentry {flag} :
    AsyncReentry.Pass flag mode src ↔
      Accepted sys s AsyncReentry.lexAll AsyncReentry.parse mode src
        (fun p => p.asyncFlag = flag ∧ (AsyncReentryComposition.implementation p).Passes) := by
  rw [accepted_iff, ← AsyncReentryComposition.pass_iff]
  rfl

open Flow (Runs)

theorem temporal_day :
    TemporalDay.Fragments.Pass mode src ↔
      ∃ header body c items p, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks (TemporalDay.Fragments.read c) true tree) s (items,body) s) ∧
        Runs sys (resolveInput (TemporalDay.Fragments.assemble c items)) s p s ∧
        TemporalDayComposition.File mode p := by
  rw [← TemporalDayComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm (and_congr resolve_iff.symm Iff.rfl)))

theorem return_getter :
    AsyncGeneratorGetter.Pass mode src ↔
      Accepted sys s AsyncGeneratorGetter.lexAll AsyncGeneratorGetter.parse mode src
        (fun p => ∃ jobs t, AsyncGetterComposition.Trace p jobs t) := by
  rw [accepted_iff, ← AsyncGetterComposition.pass_iff]
  constructor
  · rintro ⟨ts,p,jobs,t,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,jobs,t,ran⟩
  · rintro ⟨ts,p,lex,parsed,jobs,t,ran⟩
    exact ⟨ts,p,jobs,t,lex,parsed,ran⟩

variable {files : List Modules.File}

theorem namespace_space {g n} :
    ModuleImportSpace.Observes g files n ↔
      ∃ root deps r out, Runs sys (entryFile files) s (root,deps) s ∧
        r.owner = root.name ∧ ModuleImportSpace.Reads g (root :: deps) r ∧
        ModuleSpaceComposition.Trace r out ∧ out.passed = true ∧ out.after.checks = n := by
  rw [← ModuleSpaceComposition.observes_iff]
  constructor
  · rintro ⟨r,out,read,trace,ok,count⟩
    have keep := read
    obtain ⟨root,deps,ts,eq,_,_,_,_,_,_,_,owner,_⟩ := read
    subst files
    exact ⟨root,deps,r,out,entry_iff.mpr rfl,owner,keep,trace,ok,count⟩
  · rintro ⟨root,deps,r,out,first,_,read,trace,ok,count⟩
    rw [entry_iff.mp first]
    exact ⟨r,out,read,trace,ok,count⟩

theorem deferred_import {feature} :
    ModuleDeferred.Pass feature files ↔
      ∃ root deps p, Runs sys (entryFile files) s (root,deps) s ∧ p.root = root.name ∧
        ModuleDeferredComposition.Verified feature (root :: deps) p := by
  rw [← ModuleDeferredComposition.pass_iff]
  constructor
  · rintro ⟨p,valid⟩
    cases valid.read
    exact ⟨_,_,_,entry_iff.mpr rfl,rfl,valid⟩
  · rintro ⟨root,deps,p,first,_,valid⟩
    rw [entry_iff.mp first]
    exact ⟨p,valid⟩

theorem deferred_jobs {done compare} :
    ModuleDeferredGraph.Pass done compare files ↔
      ∃ root deps p w out, Runs sys (entryFile files) s (root,deps) s ∧ p.name = root.name ∧
        ModuleDeferredGraphComposition.Verified done compare (root :: deps) p w out := by
  rw [← ModuleDeferredGraphComposition.pass_iff]
  constructor
  · rintro ⟨p,w,out,valid⟩
    cases valid.parsed
    exact ⟨_,_,_,_,_,entry_iff.mpr rfl,rfl,valid⟩
  · rintro ⟨root,deps,p,w,out,first,_,valid⟩
    rw [entry_iff.mp first]
    exact ⟨p,w,out,valid⟩

end JsProof.JSCert.Registered.Files
