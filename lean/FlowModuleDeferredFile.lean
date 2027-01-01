import FlowModuleDeferredScript

/-!
Keep file identity, module loading, linking, feature selection and eager
setup separate from execution. The terminal cell is required to match
the independently specified trigger table, including the cache contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

open ModuleDeferred (Log initial)

def Trace (p : Client) : Prop :=
  Flow.VM.Trace (expand p.dependency.linked.body)
    (Flow.VM.start (script p) initial) (Flow.VM.start (.done ()) p.expected)

structure Verified (feature : Bool) (files : List Modules.File) (p : Client) : Prop where
  read : ModuleDeferred.Read.Reads files p
  names : ModuleSourceBinding.unique files = true
  metadata : p.input.operation.requiresPrivate = feature
  loaded : Modules.Loads p.database [] [p.root] (.ready (p.input.order ++ [p.root]))
  linked : Modules.Links p.database p.root .ready
  before : ModuleDeferred.eager p.input.record = [p.input.setup]
  trace : Trace p

def Pass (feature : Bool) (files : List Modules.File) := ∃ p, Verified feature files p

variable {p : Client} {feature : Bool} {files : List Modules.File}

theorem trace_iff : Trace p ↔
    p.input.initial.agrees initial.state = true ∧ p.run = (.ok (),p.expected) ∧
      p.input.final.agrees p.expected.state = true :=
  Flow.VM.execution_iff.trans (script_iff (handles _))

theorem verified_iff :
    Verified feature files p ↔ ModuleDeferred.Verified feature files p := by
  constructor
  · intro h
    obtain ⟨a,run,b⟩ := trace_iff.mp h.trace
    exact ⟨h.read,h.names,h.metadata,h.loaded,h.linked,h.before,a,run,b⟩
  · intro h
    exact ⟨h.read,h.names,h.metadata,h.loaded,h.linked,h.before,
      trace_iff.mpr ⟨h.first,h.operation,h.last⟩⟩

theorem pass_iff : Pass feature files ↔ ModuleDeferred.Pass feature files :=
  exists_congr fun _ => verified_iff

theorem sound (h : ModuleDeferred.check feature files = true) : Pass feature files :=
  pass_iff.mpr (ModuleDeferred.sound h)

theorem Trace.trigger (h : Trace p) :
    (∃ u, Flow.Visits (expand p.dependency.linked.body) (script p) initial () u) ↔
      p.input.operation.triggers = true :=
  (called _).trans (and_iff_right (trace_iff.mp h).1)

theorem Trace.protectedRun (h : Trace p) :
    Runs (guarded p.dependency.linked.body) (script p) initial () p.expected :=
  (script_iff (guarded_handles _)).mpr (trace_iff.mp h)

theorem Trace.replay (h : Trace p) (enabled : p.input.operation.triggers = true)
    (other : System Log) (state : Log) :
    p.run.2 = ⟨[p.dependency.event],some (.ok ())⟩ ∧
      Runs other force {p.run.2 with state} (.ok ()) {p.run.2 with state} := by
  rw [(trace_iff.mp h).2.1,ModuleDeferred.Program.expected,ModuleDeferred.after,ite_eq_left enabled]
  exact ⟨rfl,.read .done⟩

end JsProof.Test262.ModuleDeferredComposition
