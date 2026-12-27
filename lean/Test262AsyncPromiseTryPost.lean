import Test262AsyncPromiseTryRun

/-!
Success requires actual observer results and the complete FIFO schedule in addition to the host verdict. Every slot, including helper allocations and ignored children, must settle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Job)
open Async (Outcome)

def resultAt (s : World) (id : Nat) : Option Outcome :=
  match s.tasks.lookup id with
  | some (.settled r) => some r
  | _ => none

theorem resultAt_iff {s : World} {id : Nat} {r : Outcome} :
    resultAt s id = some r ↔ s.tasks.lookup id = some (.settled r) := by
  unfold resultAt
  cases s.tasks.lookup id with
  | none => constructor <;> intro h <;> cases h
  | some p =>
    cases p with
    | pending => constructor <;> intro h <;> cases h
    | settled => constructor <;> intro h <;> cases h <;> rfl

def settledSlots (s : World) (ids : List Nat) :=
  ids.all (fun i => (resultAt s i).isSome)

theorem all_settled {s : World} {ids} (ok : settledSlots s ids = true) :
    ∀ i ∈ ids, ∃ r, s.tasks.lookup i = some (.settled r) := by
  induction ids with
  | nil => intro i h; cases h
  | cons i ids ih =>
    unfold settledSlots at ok
    rw [List.all_cons] at ok
    obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp ok
    intro j here
    rcases List.mem_cons.mp here with rfl | more
    · cases result : resultAt s j with
      | none => rw [result] at h; cases h
      | some r => exact ⟨r,resultAt_iff.mp result⟩
    · exact ih ok j more

def File.complete (f : File) (last : Final) : Bool :=
  let c := last.context
  let s := last.world
  let x := c.invocation
  matchResult f.client x.returned &&
    decide (resultAt s x.cap.dest = some x.returned) &&
    decide (resultAt s c.observed = some Async.unitResult) &&
    decide (resultAt s c.notice.dest = some Async.unitResult) &&
    settledSlots s (List.range s.tasks.fresh) &&
    decide (last.jobs.map (event c) = expected f c) &&
    decide (s.host.reports = [Async.undef]) &&
    decide (s.verdict = .complete)

def File.Success (f : File) (last : Final) : Prop :=
  f.Execution last ∧ f.complete last = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro h
    cases run : f.run with
    | none => rw [run] at h; cases h
    | some last =>
      rw [run] at h
      exact ⟨last,(f.run_iff last).mp run,h⟩
  · rintro ⟨last,run,h⟩
    rw [(f.run_iff last).mpr run]
    exact h

structure File.Post (f : File) (last : Final) : Prop where
  callback : Matches f.client last.context.invocation.returned
  actual : last.world.tasks.lookup last.context.invocation.cap.dest =
    some (.settled last.context.invocation.returned)
  protectedResult : last.world.tasks.lookup last.context.observed = some (.settled Async.unitResult)
  child : last.world.tasks.lookup last.context.notice.dest = some (.settled Async.unitResult)
  quiescent : ∀ i ∈ List.range last.world.tasks.fresh, ∃ r,
    last.world.tasks.lookup i = some (.settled r)
  dispatch : last.jobs.map (event last.context) = expected f last.context
  once : ∀ id, PromiseMethod.wins id last.world.trace ≤ 1
  reports : last.world.host.reports = [Async.undef]
  checked : last.world.host.checks = true
  drained : last.world.tasks.queue = []
  handled : last.world.tasks.unhandled = []

variable {f : File} {last : Final}

theorem File.Success.post (ok : f.Success last) : f.Post last := by
  obtain ⟨run,ok⟩ := ok
  unfold complete at ok
  obtain ⟨ok,status⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,reports⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,dispatch⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,settled⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,child⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,protectedResult⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨callback,actual⟩ := Bool.and_eq_true_iff.mp ok
  have ready : last.world.verdict = .complete := of_decide_eq_true status
  have empty : last.world.tasks.queue = [] := by
    obtain ⟨_,_,queue,_⟩ := run
    exact queue.empty
  unfold World.verdict at ready
  rw [empty] at ready
  obtain ⟨_,_,handled,checks,_⟩ := (Async.verdict_iff .normal last.world.observed).mp ready
  exact ⟨(matchResult_iff _ _).mp callback,resultAt_iff.mp (of_decide_eq_true actual),
    resultAt_iff.mp (of_decide_eq_true protectedResult),resultAt_iff.mp (of_decide_eq_true child),
    all_settled settled,of_decide_eq_true dispatch,run.atMostOnce,of_decide_eq_true reports,
    checks,empty,handled⟩

theorem File.Success.budget (ok : f.Success last) {s : World}
    (start : f.launch = some ⟨last.context,s⟩) (fuel : Nat) :
    (∃ u, (engine f last.context).run s fuel = some u) ↔
      (expected f last.context).length ≤ fuel := by
  have eq := ok.post.dispatch
  obtain ⟨s',started,jobs,_⟩ := ok.1
  rw [start] at started
  cases started
  rw [← eq,List.length_map]
  exact jobs.budget fuel

theorem File.Success.args (ok : f.Success last) {expected : List Async.Value}
    (shape : f.body = .arguments expected) (direct : f.client = .direct) :
    f.args = expected := by
  have equal := ok.post.callback
  rw [direct] at equal
  change last.context.invocation.returned = Async.unitResult at equal
  obtain ⟨_,start,_⟩ := ok.1.synchronous
  obtain ⟨_,_,called,_⟩ := start.synchronous
  obtain ⟨_,actual,_⟩ := called
  rw [shape] at actual
  apply (args_success f.before.allocate _ _).mp
  rw [actual,equal]

end JsProof.Test262.AsyncPromiseTry
