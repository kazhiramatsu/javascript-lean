import Test262PromiseTailRun

/-!
All transient rejections must be handled by the final checkpoint. Every allocated promise must have the predicted outcome. The only possible unhandled destination is the child of the first registration. Its rejection reason differs between cleanup and sibling programs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open Async (Outcome)
open AsyncPromiseFinally (Constructor)

structure Summary where
  families : List Constructor
  visits : List Visit
  outcomes : List (Option Outcome)
  errors : List Nat
  counts : Counts
  reports : List Async.Value
  unhandled : List Nat
  deriving Repr, DecidableEq

def State.settled (s : State) (id : Nat) : Option Outcome := do
  let .settled r ← s.world.tasks.lookup id | none
  return r

def State.summary (s : State) : Summary :=
  ⟨s.core.allocations.map (fun b => b.family), s.visits,
   (List.range s.world.tasks.fresh).map s.settled, s.errors, s.counts,
   s.world.host.reports, s.world.tasks.unhandled⟩

def File.after : File → Outcome
  | .cleanup seed action _ => Async.outcome (seed || action) Async.undef
  | .siblings seed body =>
    if (body.action (Async.outcome seed Async.undef)).abrupt then
      .rejected (.object 0) else Async.unitResult

def sourceVisits : List Visit := [⟨0,3,.native⟩,⟨0,3,.native⟩]
def cleanupVisits := sourceVisits ++ [⟨3,3,.native⟩,⟨2,5,.native⟩,⟨4,3,.native⟩]

def File.expected (f : File) : Summary :=
  let initial := Async.outcome f.initial Async.undef
  let unhandled := if f.after.isRejection then [1] else []
  match f with
  | .cleanup _ rejected _ =>
    let other := Async.outcome rejected Async.undef
    ⟨[.native,.native,.subclass,.native,.native,.native,.native],cleanupVisits,
      [initial,f.after,other,other,f.after,Async.unitResult,Async.unitResult].map some,
      [],{},[],unhandled⟩
  | .siblings _ b =>
    let op := b.action initial
    ⟨[.native,.native,.native],sourceVisits,[some initial,some f.after,some Async.unitResult],
      (if op.abrupt then [0] else []), (Counts.mk 0 0).bump op.rejectedCounter,
      [Async.undef],unhandled⟩

def File.verify (f : File) (asynchronous diagnostic : Bool) : Bool :=
  decide (f.asynchronous = asynchronous ∧ f.after.isRejection = diagnostic) &&
    f.run.any (fun t => decide (t.summary = f.expected))

def File.check (f : File) := f.verify false false
def File.diagnostic (f : File) (asynchronous : Bool) := f.verify asynchronous true

structure File.Result (f : File) (asynchronous diagnostic : Bool) (t : State) : Prop where
  mode : f.asynchronous = asynchronous
  reason : f.after.isRejection = diagnostic
  execution : f.Execution t
  outcome : t.summary = f.expected

theorem File.verify_iff {f : File} {a d : Bool} :
    f.verify a d = true ↔ ∃ t, f.Result a d t := by
  rw [verify,Bool.and_eq_true]
  constructor
  · rintro ⟨shape,ok⟩
    obtain ⟨mode,rejection⟩ := of_decide_eq_true shape
    cases done : f.run with
    | none => rw [done] at ok; cases ok
    | some t =>
      rw [done] at ok
      exact ⟨t,mode,rejection,File.run_iff.mp done,of_decide_eq_true ok⟩
  · rintro ⟨t,result⟩
    refine ⟨decide_eq_true ⟨result.mode,result.reason⟩,?_⟩
    rw [File.run_iff.mpr result.execution]
    exact decide_eq_true result.outcome

variable {f : File} {a d : Bool} {s t : State}

theorem File.Result.exclusive (ok : f.Result a d t) {b e : Bool} (other : f.verify b e = true) :
    a = b ∧ d = e := by
  obtain ⟨_,more⟩ := File.verify_iff.mp other
  exact ⟨ok.mode.symm.trans more.mode, ok.reason.symm.trans more.reason⟩

theorem File.Result.effects (ok : f.Result a d t) :
    ∃ first jobs added, f.launch = some first ∧ jobs.map label = f.order ∧
      jobs = first.world.tasks.queue ++ added ∧
      Async.Change first.world.tasks t.world.tasks added ∧
      PromiseMethod.Delta first.world.record t.world.record ∧ t.world.tasks.queue = [] := by
  obtain ⟨first,jobs,start,run,order⟩ := ok.execution
  obtain ⟨added,fifo,change⟩ := job_promises run
  exact ⟨first,jobs,added,start,order,fifo,change,job_effects run,run.empty⟩

theorem File.Result.checkpoint (ok : f.Result a d t) :
    t.world.host.reports = (if a then [Async.undef] else []) ∧
    t.world.tasks.unhandled = (if d then [1] else []) := by
  rw [← ok.mode,← ok.reason]
  have reports := congrArg Summary.reports ok.outcome
  have late := congrArg Summary.unhandled ok.outcome
  cases f <;> exact ⟨reports,late⟩

theorem File.Result.child (ok : f.Result a d t) :
    t.settled 1 = some f.after := by
  have out := congrArg Summary.outcomes ok.outcome
  change (List.range t.world.tasks.fresh).map t.settled = _ at out
  have len := congrArg List.length out
  rw [List.length_map,List.length_range] at len
  rw [len] at out
  cases f with
  | cleanup _ _ _ => exact (List.cons.inj (List.cons.inj out).2).1
  | siblings _ _ => exact (List.cons.inj (List.cons.inj out).2).1

end JsProof.Test262.PromiseTail
