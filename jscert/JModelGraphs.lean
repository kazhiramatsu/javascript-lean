import JModelRequests
import JModelContexts
import FlowClassHomeFile
import FlowClassSpreadFile
import FlowClassSuperItemsFile
import FlowClassCopyFile
import FlowDynamicLeafFile
import FlowDynamicSourceObjectFile
import FlowModuleLiveFile
import FlowModuleNamespaceFile
import FlowModuleGlobalFile
import FlowModuleNamesFile
import FlowModuleBindingsFile
import FlowClassSuperFile
import FlowModuleMetaFile
import FlowTemporalMatrixFile
import FlowDynamicArgumentFile
import FlowTemporalBoundaryFile
import FlowClassMethodFile

/-!
Checked computed keys, argument lists, property transfers and graph evaluation.
The graph adapters require both the exact root and a successful read of the
whole input before any module is run. A hashbang does not add a harness.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem computed_home :
    ComputedHome.Pass mode src ↔
      Accepted sys s ComputedHome.lex ComputedHome.parse mode src
        (fun p => ∃ t, ComputedHome.HomeFlow.Execution p t) := by
  rw [accepted_iff, ← ComputedHome.HomeFlow.pass_iff]
  rfl

theorem spread_arguments :
    SpreadScripts.Pass mode src ↔
      Accepted sys s SpreadScripts.lexAll SpreadScripts.parse mode src
        (fun ss => ∃ stmt, ss = [stmt] ∧ ∃ t, SpreadScripts.SpreadFlow.Execution stmt t) := by
  rw [accepted_iff, ← SpreadScripts.SpreadFlow.pass_iff]
  constructor
  · rintro ⟨ts,stmt,t,lexed,read,ran⟩
    exact ⟨ts,[stmt],lexed,read,stmt,rfl,t,ran⟩
  · rintro ⟨ts,_,lexed,read,stmt,rfl,t,ran⟩
    exact ⟨ts,stmt,t,lexed,read,ran⟩

theorem object_copy {profile} :
    CopyScripts.Pass profile mode src ↔
      Accepted sys s CopyScripts.lexAll CopyScripts.parse mode src
        (fun ss => ∃ stmt, ss = [stmt] ∧ CopyScripts.CopyFlow.Valid profile stmt) := by
  rw [accepted_iff, ← CopyScripts.CopyFlow.pass_iff]
  constructor
  · rintro ⟨ts,stmt,lexed,read,ran⟩
    exact ⟨ts,[stmt],lexed,read,stmt,rfl,ran⟩
  · rintro ⟨ts,_,lexed,read,stmt,rfl,ran⟩
    exact ⟨ts,stmt,lexed,read,ran⟩

theorem super_program {profile} :
    SuperScripts.Pass profile mode src ↔
      Accepted sys s (SuperScripts.lexAll profile) (SuperScripts.parse profile) mode src
        (fun ss => ss ≠ [] ∧ SuperScripts.SuperFlow.Complete profile ss) := by
  rw [accepted_iff, ← SuperScripts.SuperFlow.pass_iff]
  rfl

theorem super_method :
    SuperMethod.Pass mode src ↔
      Accepted sys s SuperMethod.lexAll SuperMethod.parse mode src
        (fun p => ∃ t, SuperMethod.MethodFlow.Execution mode p t) := by
  rw [← SuperMethod.MethodFlow.pass_iff]
  exact execution

open Flow (Runs)
variable {files : List Modules.File}

theorem dynamic_leaf :
    DynamicLeaf.Pass mode files ↔
      ∃ source dep p last,
        Runs sys (entryFile files) s (source,[dep]) s ∧
        DynamicLeafComposition.Success mode source dep p last := by
  rw [← DynamicLeafComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr entry_iff.symm Iff.rfl

theorem dynamic_source_object :
    DynamicSourceObject.Pass mode files ↔
      ∃ source p, Runs sys (entryFile files) s (source,[]) s ∧
        DynamicSourceObjectComposition.Obtained mode source.source p := by
  rw [← DynamicSourceObjectComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr entry_iff.symm Iff.rfl

theorem read_graph {A : Type} {input : Option A} {a : A}
    {head : Modules.File} {tail : List Modules.File} {P : Prop} :
    (files = head :: tail ∧ input = some a ∧ P) ↔
      (Runs sys (entryFile files) s (head,tail) s ∧ Runs sys (resolveInput input) s a s ∧ P) :=
  and_congr entry_iff.symm (and_congr resolve_iff.symm Iff.rfl)

theorem live_module :
    ModuleLive.Pass files ↔
      ∃ entry rest g last, Runs sys (entryFile files) s (entry,rest) s ∧
        Runs sys (resolveInput (ModuleLive.Parse.graph files)) s g s ∧
        ModuleLiveComposition.Evaluated g entry.name last := by
  rw [← ModuleLiveComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => read_graph

theorem namespace_module :
    ModuleNamespace.Pass files ↔
      ∃ entry rest g last, Runs sys (entryFile files) s (entry,rest) s ∧
        Runs sys (resolveInput (ModuleNamespace.Parse.graph files)) s g s ∧
        ModuleNamespaceComposition.Evaluated g entry.name last ∧ 0 < last.checks := by
  rw [← ModuleNamespaceComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => read_graph

theorem names_module :
    ModuleNames.Pass files ↔
      ∃ entry rest g last, Runs sys (entryFile files) s (entry,rest) s ∧
        Runs sys (resolveInput (ModuleNames.Parse.graph files)) s g s ∧
        ModulePrograms.Evaluated ModuleNamesComposition.actions g entry.name last ∧
        0 < last.checks := by
  rw [← ModuleNamesComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => read_graph

theorem meta_module :
    ModuleMeta.Pass files ↔
      ∃ entry rest g last, Runs sys (entryFile files) s (entry,rest) s ∧
        Runs sys (resolveInput (ModuleMeta.Parse.graph files)) s g s ∧
        ModuleMeta.relevant g = true ∧
        ModulePrograms.Evaluated ModuleMetaComposition.actions g entry.name last := by
  rw [← ModuleMetaComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => read_graph

theorem global_module :
    ModuleGlobal.Pass files ↔
      ∃ entry rest g last, Runs sys (entryFile files) s (entry,rest) s ∧
        ModuleGlobalComposition.Installed true ModuleGlobal.standard ∧
        Runs sys (resolveInput (ModuleGlobal.Read.graph files)) s g s ∧
        ModulePrograms.Evaluated (ModuleGlobalComposition.actions ModuleGlobal.standard)
          g entry.name last ∧ 0 < last.helpers := by
  rw [← ModuleGlobalComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr entry_iff.symm
      (and_congr Iff.rfl (and_congr resolve_iff.symm Iff.rfl))

def ModulesRun (sys : Flow.System W Q R) (s : W) (files : List Modules.File) : Prop :=
  ∃ entry rest g last, Runs sys (entryFile files) s (entry,rest) s ∧
    Runs sys (resolveInput (ModuleBindings.Read.graph files)) s g s ∧
    ModulePrograms.Evaluated ModuleBindingsComposition.actions g entry.name last

theorem bindings_module :
    ModuleBindings.Pass files ↔ ModulesRun sys s files := by
  rw [← ModuleBindingsComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => read_graph

theorem hashbang_module :
    ModuleBindings.RawPass files ↔ ModulesRun sys s files ∧
      ∃ file rest, Runs sys (entryFile files) s (file,[]) s ∧
        bytes file.source = '#'::'!'::'\n'::rest ∧ Runtime.Lex.Scanned false true rest [] := by
  rw [← ModuleBindingsComposition.raw_iff,ModuleBindingsComposition.RawPass,
    ModuleBindingsComposition.pass_iff]
  exact and_congr bindings_module (exists_congr fun _ => exists_congr fun _ =>
    and_congr entry_iff.symm Iff.rfl)

theorem temporal_matrix :
    TemporalMatrix.Staged.Pass mode src ↔
      ∃ header body c items p, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks (TemporalMatrix.read c) true tree) s (items,body) s) ∧
        Runs sys (resolveInput (TemporalMatrix.assemble items)) s p s ∧
        TemporalMatrixComposition.File mode c p := by
  rw [← TemporalMatrixComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm (and_congr resolve_iff.symm Iff.rfl)))

theorem dynamic_argument :
    DynamicArgument.Pass mode files ↔
      ∃ root deps p initial last report, Runs sys (entryFile files) s (root,deps) s ∧
        DynamicArgumentComposition.Completed mode root deps p initial last report := by
  rw [← DynamicArgumentComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr entry_iff.symm Iff.rfl

theorem temporal_boundary :
    TemporalBoundary.Fragments.Pass mode src ↔
      ∃ header body tokens p, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks TemporalBoundary.Fragments.read true tree) s (tokens,body) s) ∧
        Runs sys (resolveInput (TemporalBoundary.Fragments.assemble tokens)) s p s ∧
        TemporalBoundaryComposition.File mode p := by
  rw [← TemporalBoundaryComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm (and_congr resolve_iff.symm Iff.rfl)))

end JsProof.JSCert.Registered.Files
