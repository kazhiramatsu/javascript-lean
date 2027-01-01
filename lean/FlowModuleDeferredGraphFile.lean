import FlowModuleDeferredGraphTrace

/-!
Both harness switches remain part of the comparison. Linking and the
source projection are required before the execution can contribute a
result for this graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (Context)

structure Verified (done compare : Bool) (files : List Modules.File)
    (p : Graph) (w : World) (result : Context) : Prop where
  parsed : ModuleDeferredGraph.Read.Reads files p
  distinct : ModuleSourceBinding.unique files = true
  declarations : p.interface = true
  deferred : ModuleDeferredGraph.hasDeferred p = true
  reported : p.root.done = done
  awaits : ModuleDeferredGraph.asynchronous p = done
  harness : ModuleDeferredGraph.usesComparison p = compare
  loaded : ∃ visited, Modules.Loads p.database [] [p.name] (.ready visited) ∧
    visited.length = files.length
  linked : Modules.Links p.database p.name .ready
  run : ∃ jobs, Trace p jobs w result

def Pass (done compare : Bool) (files : List Modules.File) :=
  ∃ p w result, Verified done compare files p w result

variable {done compare : Bool} {files : List Modules.File}
  {p : Graph} {w : World} {result : Context}

theorem verified_iff :
    Verified done compare files p w result ↔
      ModuleDeferredGraph.Verified done compare files p w result := by
  constructor
  · intro h
    obtain ⟨jobs,run⟩ := h.run
    obtain ⟨scheduled,root,last⟩ := trace_iff.mp run
    exact ⟨h.parsed,h.distinct,h.declarations,h.deferred,h.reported,h.awaits,h.harness,
      h.loaded,h.linked,initial_iff.mp ⟨jobs,scheduled⟩,root,last⟩
  · intro h
    obtain ⟨jobs,scheduled⟩ := initial_iff.mpr h.dependencies
    exact ⟨h.parsed,h.distinct,h.declarations,h.deferred,h.reported,h.awaits,h.harness,
      h.loaded,h.linked,jobs,trace_iff.mpr ⟨scheduled,h.assertions,h.completed⟩⟩

theorem pass_iff : Pass done compare files ↔ ModuleDeferredGraph.Pass done compare files :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => verified_iff

theorem sound (h : ModuleDeferredGraph.check done compare files = true) : Pass done compare files :=
  pass_iff.mpr (ModuleDeferredGraph.sound h)

theorem Verified.ordering (h : Verified done compare files p w result) :
    ∃ names first jobs,
      ModuleDeferredGraph.collect p {} p.root.edges [] = some names ∧
      Walks p {} (ModuleDeferredGraph.visits names []) first ∧ Drained first jobs w ∧
      (∀ n, ModuleDeferredGraph.drain n first = some w ↔ jobs.length < n) ∧
      quiet w = true ∧ Runs machine (observations p p.root.steps) {world := w} () result ∧
      quiet result.world = true := by
  obtain ⟨jobs,trace⟩ := h.run
  obtain ⟨scheduled,root,last⟩ := trace_iff.mp trace
  obtain ⟨names,first,found,walked,done⟩ := scheduled_iff.mp scheduled
  exact ⟨names,first,jobs,found,walked,done,budget done,(drained_iff.mp done).2,
    observations_iff.mpr root,last⟩

end JsProof.Test262.ModuleDeferredGraphComposition
