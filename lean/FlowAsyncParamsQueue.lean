import FlowAsyncParamsEffects

/-! Registration precedes the trailing Script checks. Drain afterward
    with the shared FIFO program. Its result includes the real reactions,
    including a failing second callback and any duplicate report. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncDelegateComposition (issue scheduler)
open AsyncParams (Stage)
variable {n : Native} {l : Listener} {w u : Frame} {s t : Machine}
  {history : List Turn} {steps : List Step}

def attach (n : Native) (l : Listener) : Code Machine :=
  (port.lift id (issue (AsyncParams.register n l))).bind fun _ =>
    .read fun f => .done f.queue.machine

theorem attach_iff {e : Evaluation} {stage : Stage} :
    Runs machine (attach n l) (returned e stage) s u ↔
      AsyncParams.launch n l = some s ∧ u = {returned e stage with queue := promises s} := by
  rw [attach,Runs.bind_iff,AsyncParams.launch]
  constructor
  · rintro ⟨⟨⟩,v,first,rest⟩
    obtain ⟨q,issued,rfl⟩ := port_iff.mp first
    obtain ⟨tasks,ok,rfl⟩ := AsyncDelegateComposition.issue_iff.mp issued
    cases Runs.read_iff.mp rest
    rw [ok]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨tasks,issued,done⟩ := AsyncEdge.bind_some ok
    cases done
    exact ⟨(),_,port_iff.mpr ⟨_,AsyncDelegateComposition.issue_iff.mpr
      ⟨tasks,issued,rfl⟩,rfl⟩,.read .done⟩

def reactions (steps : List Step) : Code (List Turn) :=
  .read fun f =>
    .write {f with queue := {f.queue with pending := steps}} <|
      (port.lift id scheduler.drain).bind fun seen =>
        .read fun u => insist u.queue.pending.isEmpty (.done seen)

theorem reactions_iff :
    Runs machine (reactions steps) {w with queue := promises s} history u ↔
      history = steps.map Step.turn ∧
      AsyncDelegate.Runs s steps u.queue.machine ∧ AsyncDelegateComposition.Idle u.queue.machine ∧
      u = {w with queue := promises u.queue.machine} := by
  rw [reactions,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨seen,v,drain,tail⟩
    obtain ⟨q,ran,rfl⟩ := port_iff.mp drain
    obtain ⟨empty,done⟩ := insist_iff.mp (Runs.read_iff.mp tail)
    cases done
    obtain ⟨turns,eq,ok,idle⟩ := AsyncDelegateComposition.drain_complete.mp
      ⟨ran,List.isEmpty_iff.mp empty⟩
    exact ⟨turns,ok,idle,congrArg (fun a => {w with queue := a}) eq⟩
  · rintro ⟨rfl,ok,idle,eq⟩
    have run := (AsyncDelegateComposition.drain_complete
      (h := emptyHeap) (w := promises u.queue.machine)).mpr ⟨rfl,rfl,ok,idle⟩
    refine ⟨_,{w with queue := promises u.queue.machine},port_iff.mpr
      ⟨_,run.1,rfl⟩,.read (insist_iff.mpr ⟨rfl,?_⟩)⟩
    exact Runs.done_iff.mpr ⟨rfl,eq.symm⟩

def report (turn : Turn) : Option Async.Value := AsyncParams.notification ⟨turn,[]⟩

theorem recorded (xs : List Step) :
    (xs.map Step.turn).filterMap report = xs.filterMap AsyncParams.notification := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih]
    rfl

end JsProof.Test262.AsyncParamsComposition
