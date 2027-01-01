import FlowDynamicOptionOrder

/-!
Original source and graph, including assertion order and the full
unhandled-rejection checkpoint for either host timing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition.Order
open DynamicOption.Order
open Flow.Linear (Code machine effect expansion fetch insist isolate)
open Flow (Runs)

def recover : Code Pool Async.Value := .action drain "missing rejection"

def Handled (reason : Async.Value) (early : Bool) (s : Pool) : Prop :=
  ∃ u t, Flow.VM.Trace expansion (Flow.VM.start (host reason early) s)
      (Flow.VM.start (.done ()) u) ∧
    Flow.VM.Trace expansion (Flow.VM.start recover u) (Flow.VM.start (.done reason) t) ∧
    DynamicOption.Order.Handled reason u t

structure Completed (strict : Bool) (source : String) (p : Client) : Prop where
  raw : Parsed strict source p
  sent : Flow.VM.Trace expansion (Flow.VM.start (send p.first p.second) {log := initial})
    (Flow.VM.start (.done (DynamicOption.ascii "1")) (after p.first p.second))
  asserted : Runs machine (asserts p) (after p.first p.second).log () (after p.first p.second).log
  terminal : ∀ reason early, Handled reason early (after p.first p.second).tasks

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root p, files = [root] ∧ Completed strict root.source p

variable {strict : Bool} {source : String} {p : Client} {files : List Modules.File}

theorem handled_iff {reason : Async.Value} {early : Bool} {s : Pool} :
    Handled reason early s ↔ ∃ u t, notify s (DynamicOption.ascii "1") reason early = some u ∧
      DynamicOption.Order.Handled reason u t := by
  constructor
  · rintro ⟨u,t,begin,_,ok⟩
    exact ⟨u,t,(ModuleLocals.exact_step (host_eq _ _ _)).mp (Flow.VM.execution_iff.mp begin),ok⟩
  · rintro ⟨u,t,start,ok⟩
    exact ⟨u,t,Flow.VM.execution_iff.mpr ((ModuleLocals.exact_step (host_eq _ _ _)).mpr start),
      Flow.VM.execution_iff.mpr (Flow.Runs.action_iff.mpr ok.callback),ok⟩

theorem completed_iff : Completed strict source p ↔ DynamicOption.Order.Completed strict source p := by
  constructor
  · intro h
    exact ⟨h.raw,pushed (push_first _),pushed (push_next _ _),
      (issued_eq _ _).symm.trans (Flow.Linear.trace_iff.mp h.sent),final_log _ _,
      (verify_iff _).mp (asserts_iff.mp h.asserted),fun r e => handled_iff.mp (h.terminal r e)⟩
  · intro h
    exact ⟨h.raw,Flow.Linear.trace_iff.mpr ((issued_eq _ _).trans h.dispatched),
      asserts_iff.mpr ((verify_iff _).mpr h.asserts),fun r e => handled_iff.mpr (h.host r e)⟩

theorem pass_iff : Pass strict files ↔ DynamicOption.Order.Pass strict files :=
  ⟨fun ⟨_,_,same,h⟩ => ⟨_,_,same,completed_iff.mp h⟩,
   fun ⟨_,_,same,h⟩ => ⟨_,_,same,completed_iff.mpr h⟩⟩

theorem sound (ok : DynamicOption.Order.check files = true) : ∀ strict, Pass strict files :=
  fun strict => pass_iff.mpr (DynamicOption.Order.sound ok strict)

theorem timing (reason : Async.Value) :
    ∃ u v t z : Pool, u.unhandled = [0] ∧ v.unhandled = [] ∧ t.unhandled = [] ∧ z.unhandled = [] ∧
      Runs machine (ModuleLocals.commit fun s => refuse s (DynamicOption.ascii "1") reason)
        ({} : Pool).alloc () u ∧
      Runs machine (AsyncTaskComposition.issue [.alloc,.on 0 ()]) u () t ∧
      Runs machine (AsyncTaskComposition.issue [.alloc,.on 0 ()]) ({} : Pool).alloc () v ∧
      Runs machine (ModuleLocals.commit fun s => refuse s (DynamicOption.ascii "1") reason) v () z := by
  obtain ⟨u,t,refused,tracked,watch,quiet⟩ := tracked_then_removed reason
  obtain ⟨v,z,ready,empty,late,quiet'⟩ := installed_first reason
  exact ⟨u,v,t,z,tracked,empty,quiet,quiet',
    (ModuleLocals.exact_step (ModuleLocals.commit_eq
      (fun s => refuse s (DynamicOption.ascii "1") reason) _)).mpr refused,
    (ModuleLocals.exact_step (watch_eq u)).mpr watch,
    (ModuleLocals.exact_step (watch_eq _)).mpr ready,
    (ModuleLocals.exact_step (ModuleLocals.commit_eq
      (fun s => refuse s (DynamicOption.ascii "1") reason) v)).mpr late⟩

end JsProof.Test262.DynamicOptionComposition.Order
