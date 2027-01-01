import FlowDynamicArgumentTrace
import FlowDynamicArgumentFinish
import Test262DynamicArgument

/-!
Replay the full graph in the selected Script mode. Every segment has a
matching isolated module execution and one FIFO namespace resumption.
There is no conversion of a failed observation to a successful return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

structure Completed (strict : Bool) (root : Modules.File) (deps : List Modules.File)
    (p : DynamicArgument.Program) (s : State) (t : Context) (r : Report) : Prop where
  files : Modules.distinct (root.name :: deps.map Modules.File.name) = true
  parsed : Read.Parsed strict root.source p
  setup : Setup p.pre s
  execution : Trace root.name strict ⟨s,beginRun⟩ p.body deps t
  notified : Published t.jobs r
  clear : Quiet r

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root deps p s t r, files = root :: deps ∧ Completed strict root deps p s t r

variable {strict : Bool} {files : List Modules.File} {root : Modules.File}
  {deps : List Modules.File} {p : DynamicArgument.Program} {s : State} {t : Context} {r : Report}

theorem completed_iff : Completed strict root deps p s t r ↔
    DynamicArgument.Completed strict root deps p s t r :=
  ⟨fun h => ⟨h.files,h.parsed,setup_iff.mp h.setup,trace_iff.mp h.execution,
      published_iff.mp h.notified,h.clear⟩,
   fun h => ⟨h.files,h.parsed,setup_iff.mpr h.setup,trace_iff.mpr h.execution,
      published_iff.mpr h.notified,h.clear⟩⟩

theorem pass_iff : Pass strict files ↔ DynamicArgument.Pass strict files :=
  ⟨fun ⟨_,_,_,_,_,_,same,h⟩ => ⟨_,_,_,_,_,_,same,completed_iff.mp h⟩,
   fun ⟨_,_,_,_,_,_,same,h⟩ => ⟨_,_,_,_,_,_,same,completed_iff.mpr h⟩⟩

theorem sound (ok : DynamicArgument.check strict files = true) : Pass strict files :=
  pass_iff.mpr (DynamicArgument.sound ok)

theorem both (ok : DynamicArgument.bothModes files = true) : ∀ strict, Pass strict files :=
  fun strict => pass_iff.mpr (DynamicArgument.both ok strict)

theorem Completed.observations (h : Completed strict root deps p s t r) :
    p.body.length = deps.length ∧ r.calls = [returned] ∧ r.pool.queue = [] ∧
      r.pool.unhandled = [] ∧
      (∀ i, i < r.pool.fresh → ∃ v, r.pool.lookup i = some (.settled (.fulfilled v))) :=
  (completed_iff.mp h).observations

theorem Completed.at_index (h : Completed strict root deps p s t r) {i : Nat} {seg : Segment}
    (found : item p.body i = some seg) :
    ∃ before f u after, item deps i = some f ∧
      Checked root.name strict before seg f u after ∧
      ModuleLiveComposition.Evaluated [u.ns.src] f.name u.ns.slots ∧
      (u.subscribed.pool.notify u.m.pool.fresh [.resumeNamespace]
        (namespaceResult u.m.pool.fresh)).queue =
        [(.resumeNamespace,namespaceResult u.m.pool.fresh)] ∧
      after.jobs.pool.queue = [] ∧
      after.jobs.pool.lookup u.m.pool.fresh = some (.settled (namespaceResult u.m.pool.fresh)) ∧
      u.ns.read seg.first.key = some (.value (.scalar seg.first.expected)) ∧
      u.ns.read seg.second.key = some (.value (.scalar seg.second.expected)) := by
  obtain ⟨before,f,u,after,atDep,step⟩ := (trace_iff.mp h.execution).at_index found
  have live : ModuleLiveComposition.Evaluated [u.ns.src] f.name u.ns.slots :=
    ModuleLiveComposition.evaluated_iff.mpr ⟨step.dependency.linked,step.dependency.evaluated⟩
  obtain ⟨queued,empty,value⟩ := step.delivery
  exact ⟨before,f,u,after,atDep,step,live,queued,empty,value,step.first,step.second⟩

end JsProof.Test262.DynamicArgumentComposition
