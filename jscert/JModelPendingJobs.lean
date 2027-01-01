import JModelInitialization
import JModelRequests
import FlowClassProbeAccess
import FlowClassSlotContext
import FlowModuleJobsFile
import FlowModuleTreeFile
import FlowTemporalZoneBagFile

/-!
A module graph retains each complete scanner witness, including the
initial line flag. A graph with a successful root has an entry and a
single joined trace for all pending jobs.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem top_level_jobs {helper} :
    ModuleJobs.Pass helper src ↔
      Accepted sys s ModuleJobs.lexAll ModuleJobs.parse false src
        (fun p => ∃ before last, ModuleJobsComposition.Trace helper p before last) := by
  rw [accepted_iff, ← ModuleJobsComposition.pass_iff]
  constructor
  · rintro ⟨h,b,ts,p,before,last,eq,head,lex,_,read,trace⟩
    exact ⟨ts,p,⟨h,b,eq,head,lex⟩,read,before,last,trace⟩
  · rintro ⟨ts,p,⟨h,b,eq,head,lex⟩,read,before,last,trace⟩
    exact ⟨h,b,ts,p,before,last,eq,head,lex,ModuleAsync.full_source lex,read,trace⟩

def SourceRead (f : Modules.File) (p : ModuleTree.Source) : Prop :=
  Modules.fileFormat f.name = some .javascript ∧ p.name = f.name ∧
    (∃ n ts, Runtime.Lex.scan false n true (bytes f.source) = some ts ∧
      ModuleTree.Read.instructions ts.length ts = some (p.requests,p.body)) ∧
    Modules.admissible p.info = true

theorem source_read {f p} : ModuleTree.Parsed f p ↔ SourceRead f p := by
  constructor
  · rintro ⟨fmt,eq,⟨ts,scan,read⟩,ok⟩
    obtain ⟨n,ran⟩ := finite_scan scan
    exact ⟨fmt,eq,⟨n,ts,ran,read⟩,ok⟩
  · rintro ⟨fmt,eq,⟨n,ts,ran,read⟩,ok⟩
    exact ⟨fmt,eq,⟨ts,Runtime.Lex.scan_sound ran,read⟩,ok⟩

inductive ScannedFiles : List Modules.File → ModuleTree.Graph → Prop where
  | nil : ScannedFiles [] []
  | cons : SourceRead f p → ScannedFiles fs ps → ScannedFiles (f :: fs) (p :: ps)

theorem read_each {fs ps} :
    ModuleTree.Reads fs ps ↔ ScannedFiles fs ps := by
  constructor
  · intro ok
    induction ok with
    | nil => exact .nil
    | cons scan _ rest => exact .cons (source_read.mp scan) rest
  · intro ok
    induction ok with
    | nil => exact .nil
    | cons scan _ rest => exact .cons (source_read.mpr scan) rest

theorem module_tree {files : List Modules.File} :
    ModuleTree.Pass files ↔
      ∃ f fs root deps t, Flow.Runs sys (entryFile files) s (f,fs) s ∧ SourceRead f root ∧
        ScannedFiles fs deps ∧ ModuleTreeComposition.Trace root deps t := by
  rw [← ModuleTreeComposition.pass_iff]
  constructor
  · rintro ⟨root,others,last,read,ran⟩
    cases read with
    | cons first rest => exact ⟨_,_,_,_,_,entry_iff.mpr rfl,source_read.mp first,read_each.mp rest,ran⟩
  · rintro ⟨f,fs,root,deps,t,start,parsed,all,ran⟩
    rw [entry_iff.mp start]
    exact ⟨_,_,_,.cons (source_read.mpr parsed) (read_each.mpr all),ran⟩

theorem bag_zone :
    TemporalZoneBag.Certified mode src ↔
      Accepted sys s TemporalZoneBag.lexAll TemporalZoneBag.parse mode src
        (fun p => TemporalZoneBagComposition.File mode p ∧
          TemporalZoneBagComposition.Execution mode TemporalZoneBag.realm p
            (TemporalZoneBag.world p.kind)) := by
  rw [accepted_iff, ← TemporalZoneBagComposition.certified_iff]
  rfl

theorem argument_probes {helper} :
    ArgumentProbes.Pass helper mode src ↔
      Accepted sys s SearchScripts.lexAll ArgumentProbes.parseProgram mode src
        (fun p => p.isEmpty = false ∧ ∃ log, ArgumentProbes.ProbeFlow.Traced mode helper p log) := by
  rw [accepted_iff, ← ArgumentProbes.ProbeFlow.pass_iff]
  rfl

theorem argument_contexts {helper} :
    ArgumentContexts.Pass helper mode src ↔
      Accepted sys s SearchScripts.lexAll ArgumentContexts.parseProgram mode src
        (fun p => ∃ t, ArgumentContexts.ContextFlow.Traced mode helper p t) := by
  rw [accepted_iff, ← ArgumentContexts.ContextFlow.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
