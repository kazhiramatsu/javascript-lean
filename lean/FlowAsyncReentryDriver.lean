import FlowAsyncReentryCheck
import FlowAsyncEdgePrefix

/-!
Task dispatch follows the Promise FIFO. Each committed batch appends
one stamp, including pass-through jobs and both terminal outcomes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReentryComposition
open AsyncReentry
open AsyncGeneratorQueue (Step Continuation Response beginRequest)
open Values (Datum Text)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def notify (a : Actor) (dst : Nat) (v : Async.Value) : Emit :=
  .done ({a with reports := a.reports ++ [v]},[success dst])

def handle (p : Client) (fresh : Nat) (a : Actor) : Job → Emit
  | (.awaitValue id k,out) => awaken p fresh a id (AsyncGeneratorQueue.resume id k out)
  | (.inspect dst,out) => inspect p a out dst
  | (.first dst,out) => startLast p fresh a out dst
  | (.middle dst,out) => innerResult p a out dst
  | (.last id dst,out) => finalResult p a out id dst
  | (.rescue _ dst,.fulfilled v) => .done (a,[.settle dst (.fulfilled v)])
  | (.rescue _ dst,.rejected e) => notify a dst e
  | (.report dst,.fulfilled v) | (.report dst,.rejected v) => notify a dst v

theorem handle_eq (p fresh a j w) :
    effect (handle p fresh a j) w = (dispatch p fresh a j).map (fun x => (x,w)) := by
  obtain ⟨task,r⟩ := j
  cases task with
  | awaitValue => exact awaken_eq _ _ _ _ _ _ _
  | inspect => exact inspect_eq _ _ _ _ _
  | first => exact startLast_eq _ _ _ _ _ _
  | middle => exact innerResult_eq _ _ _ _ _
  | last => exact finalResult_eq _ _ _ _ _ _
  | rescue | report => cases r <;> rfl

def record (p : Client) (fresh : Nat) (a : Actor) (j : Job) : Emit :=
  (handle p fresh a j).bind fun out => .done ({out.1 with history := a.history ++ [mark j]},out.2)

theorem record_eq (p fresh a j w) :
    effect (record p fresh a j) w = (next p fresh a j).map (fun x => (x,w)) := by
  rw [record,Flow.Linear.sequence,handle_eq,next]
  rcases dispatch p fresh a j with _|⟨_,_⟩ <;> rfl

def plans (p : Client) : AsyncEdgeComposition.Plans (driver p) :=
  ⟨launch p,record p,launch_eq p,record_eq p⟩

abbrev implementation (p : Client) := (plans p).implementation
abbrev Trace (p : Client) := (implementation p).Trace

variable {p : Client} {s t u : World} {js : List Job} {n : Nat}

theorem trace_iff : Trace p s js t ↔ Execution p s js t :=
  (implementation p).trace_iff

theorem seen (run : Trace p s js t) (cut : (implementation p).Prefix n u) :
    u.data.history = (js.take n).map mark := by
  apply cut.history run (fun jobs actor => actor.history = jobs.map mark)
  · intro _ _ started
    exact (starts_empty (p := p) started).1
  · intro prior fresh x j y ops step known
    rw [recorded (p := p) (fresh := fresh) (job := j) (a := x) (ops := ops) step,known,List.map_append]
    rfl

theorem schedule_exact (run : Trace p s js t) :
    (s.tasks.lookup 0).isSome = true ∧ s.data.reports = [] ∧
      t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] ∧
      js.map mark = (expected p).history ∧ (∀ fuel, (driver p).run fuel = some t ↔
        (expected p).history.length ≤ fuel) := by
  have e := trace_iff.mp run
  exact ⟨(native_promise e).1,(native_promise e).2,(ordered e).1,(ordered e).2,
    schedule e,exact_budget e⟩

end JsProof.Test262.AsyncReentryComposition
