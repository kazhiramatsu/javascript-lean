import FlowAsyncParamsDeliver

/-! Preserve the original call and queue witnesses. The history records
    actual turns, and the terminal frame retains the exact formal
    environment and promise table. Parser validity supplies the name and
    numeric bounds required by the original facts. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Stage plan countOK)

structure Receipt where
  result : Evaluation
  listener : Listener
  promise : Native
  opened : Machine
  turns : List Turn

def program (p : AsyncParams.Program) : Code Receipt :=
  (call p).bind fun pair =>
    select (AsyncParams.listener p.observation) fun l =>
      select (AsyncParams.native (AsyncParams.finish p.form.generator pair.2)) fun n =>
        (deliver p n l pair.2).bind fun ans =>
          .done ⟨pair.1,l,n,ans.1,ans.2⟩

def Execution (p : AsyncParams.Program) (r : Receipt) (w : Frame) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program p) {})
    (Flow.VM.start (.done r) w)

variable {p : AsyncParams.Program} {r : Receipt} {w : Frame}

theorem execution_iff (valid : p.valid = true) :
    Execution p r w ↔
      AsyncParams.Execution p r.result r.listener r.promise r.opened w.queue.machine ∧
      r.turns = (plan r.promise r.listener (countOK p r.result)).map Step.turn ∧
      w = {completed p r.result with queue := promises w.queue.machine} := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨e,stage⟩,u,invoke,rest⟩
    obtain ⟨computed,rfl,rfl⟩ := call_iff.mp invoke
    obtain ⟨l,sub,next⟩ := select_iff.mp rest
    obtain ⟨n,native,tail⟩ := select_iff.mp next
    obtain ⟨⟨s,history⟩,_,ran,done⟩ := Runs.bind_iff.mp tail
    cases done
    obtain ⟨start,obs,turns,steps,clean,once,eq⟩ := deliver_iff.mp ran
    have count := ((AsyncParams.delivered_iff _ _ _).mp once).2
    exact ⟨⟨satisfies valid computed obs count,sub,(AsyncParams.native_iff _ _).mp native,
      start,steps,clean,once⟩,turns,eq⟩
  · rintro ⟨exec,turns,eq⟩
    have observed := (AsyncParams.observed_iff valid exec.common.computed).mpr
      exec.common.checked.2
    refine ⟨(r.result,p.stage r.result.bound),_,call_iff.mpr
      ⟨exec.common.computed,rfl,rfl⟩,select_iff.mpr ⟨r.listener,exec.sub,select_iff.mpr
        ⟨r.promise,(AsyncParams.native_iff _ _).mpr exec.returned,?_⟩⟩⟩
    exact Runs.bind_iff.mpr ⟨(r.opened,r.turns),w,deliver_iff.mpr
      ⟨exec.opened,observed,turns,exec.ran,exec.drained,exec.notified,eq⟩,.done⟩

theorem Execution.unique {other : Receipt} {v : Frame} (one : Execution p r w)
    (two : Execution p other v) : r = other ∧ w = v :=
  (Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)

theorem Execution.effects (valid : p.valid = true) (run : Execution p r w) :
    AsyncParams.Post p r.result r.listener r.promise r.opened w.queue.machine ∧
      r.turns.filterMap report = [Async.undef] ∧ w.scope = r.result.bound.world ∧
      w.queue.pending = [] := by
  obtain ⟨exec,seen,eq⟩ := (execution_iff valid).mp run
  refine ⟨AsyncParams.effects exec,?_,?_,?_⟩
  · rw [seen,recorded]
    exact exec.notified
  · rw [eq]; rfl
  · rw [eq]; rfl

theorem Execution.fifo (valid : p.valid = true) (run : Execution p r w) :
    ∃ added, r.turns.filterMap (fun j => AsyncDelegate.Step.job ⟨j,[]⟩) =
        r.opened.tasks.queue ++ added ∧
      Async.Change r.opened.tasks w.queue.machine.tasks added := by
  obtain ⟨exec,seen,_⟩ := (execution_iff valid).mp run
  have proj (xs : List Step) :
      (xs.map Step.turn).filterMap (fun j => AsyncDelegate.Step.job ⟨j,[]⟩) =
        xs.filterMap Step.job := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih]; rfl
  rw [seen,proj]
  exact exec.ran.fifo exec.drained.2.1

end JsProof.Test262.AsyncParamsComposition
