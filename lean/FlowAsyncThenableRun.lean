import FlowAsyncThenableDispatch
import Test262AsyncThenablePost

/-! Run from the declarations' base world, preserve the complete job list,
check each terminal requirement, and expose every possible pause point.
The sampled rows belong to the observation time and may form a strict
prefix of the eventual list in chronological order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)


def checks (f : File) : List (Frame → Bool) :=
  [fun s => s.world.tasks.queue.isEmpty,
   fun s => s.world.tasks.unhandled.isEmpty,
   fun s => (List.range s.world.tasks.fresh).all fun i =>
     match s.world.tasks.lookup i with
     | some (.settled _) => true
     | _ => false,
   fun s => s.world.host.checks,
   fun s => s.world.host.reports == [Async.undef],
   fun s => s.rows.length == f.inputs.length,
   fun s => s.sample.any (AsyncThenable.matchesNow f s)]

theorem checks_eq (f : File) (s : Frame) :
    (checks f).all (fun p => p s) = f.complete s := by
  simp only [checks,List.all_cons,List.all_nil,Bool.and_true,AsyncThenable.File.complete,
    AsyncThenable.State.quiet,Bool.and_assoc]
  rfl

def Run (f : File) (first : Frame) (jobs : List Job) (last : Frame) :=
  LinearJobs.Launch.Checked (start f) (fun _ => processor f) (fun _ _ => f.limit)
    (fun _ _ _ => checks f) f.initial () first jobs last

def Cut (f : File) (first : Frame) (n : Nat) (s : Frame) :=
  LinearJobs.Launch.Cut (start f) (fun _ => processor f) f.initial () first n s

variable {f : File} {first s t : Frame} {jobs : List Job} {n : Nat}

theorem run_iff : Run f first jobs t ↔
    (f.start = some first ∧ Reactions.Runs f.engine first jobs t ∧ jobs.length ≤ f.limit) ∧
      f.complete t = true := by
  rw [Run,LinearJobs.Launch.checked_iff,LinearJobs.Launch.trace_iff,checks_eq,
    ← Flow.Linear.runs_iff,Flow.Linear.store_iff,start_eq]
  rfl

theorem Run.cost (h : Run f first jobs t) (fuel : Nat) :
    f.engine.run first fuel = some t ↔ jobs.length ≤ fuel :=
  (LinearJobs.Launch.checked_iff.mp h).1.budget fuel

theorem Run.unique {x y : Frame} {ks : List Job}
    (h : Run f first jobs t) (other : Run f x ks y) :
    first = x ∧ jobs = ks ∧ t = y := (LinearJobs.Launch.Checked.unique h other).2

theorem Run.pause (h : Run f first jobs t) : (∃ u, Cut f first n u) ↔ n ≤ jobs.length :=
  LinearJobs.Launch.Checked.has_cut h

theorem Run.restart (h : Run f first jobs t) (cut : Cut f first n s) :
    n ≤ jobs.length ∧ Reactions.Runs f.engine s (jobs.drop n) t :=
  (LinearJobs.Launch.Cut.suffix cut h).2.2

def Trace (f : File) (t : Frame) := ∃ first jobs, Run f first jobs t

theorem trace_iff (file : File) (last : Frame) : Trace file last ↔ file.Success last := by
  constructor
  · rintro ⟨u,ks,h⟩
    obtain ⟨run,ok⟩ := run_iff.mp h
    exact ⟨⟨u,ks,run⟩,ok⟩
  · rintro ⟨⟨u,ks,run⟩,ok⟩; exact ⟨u,ks,run_iff.mpr ⟨run,ok⟩⟩

theorem Trace.post (h : Trace f t) : f.Post t :=
  ((trace_iff f t).mp h).post

theorem Trace.sample (h : Trace f t) :
    ∃ o, AsyncThenable.samples t.trace = [o] ∧ o.At t ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (decision f o) t)
        (Flow.VM.start (.done .verified) t) := by
  obtain ⟨o,seen,observed,atSample⟩ := h.post.observed
  exact ⟨o,seen,atSample,verified.mpr ⟨rfl,observed.2.2⟩⟩

end JsProof.Test262.AsyncThenableComposition
