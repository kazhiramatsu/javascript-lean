import FlowAsyncFromDrive
import FlowLinearJobs

/-! Array.fromAsync and the adapter's original generator clients share
one scheduler. Client requests dispatch only on client messages.
A continuation message must pass its stored identity and value checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

abbrev Handler (K S : Type) := Nat → Nat → K → Async.Outcome → Command K S

def Handles (f : Handler K S) (model : AsyncFromSync.Client K S) : Prop :=
  ∀ s a b k r, store (f a b k r) s = model s a b k r

def dispatch (f : Handler K S) : Job K → Command K S
  | (.resume id src w tail,r) => resume id src w tail r
  | (.client src dst k,r) => f src dst k r

variable {f : Handler K S} {model : AsyncFromSync.Client K S}

theorem Handles.dispatch_eq (h : Handles f model) (j : Job K) (s : Machine K S) :
    store (dispatch f j) s = AsyncFromSync.dispatch model s j := by
  rcases j with ⟨kind,out⟩
  cases kind with
  | «resume» => exact resume_eq _ _ _ _ _ _
  | client => exact h _ _ _ _ _

def Handles.processor (h : Handles f model) : LinearJobs.Processor (Machine K S) (Job K) where
  fifo := AsyncFromSync.engine model
  handle := dispatch f
  job := by
    intro j s t
    rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,h.dispatch_eq]; rfl

def Trace (h : Handles f model) (launch : Command K S) (valid : Machine K S → Bool)
    (s first : Machine K S) (jobs : List (Job K)) (t : Machine K S) :=
  LinearJobs.Trace h.processor launch valid s first jobs t

variable {h : Handles f model} {launch : Command K S} {valid : Machine K S → Bool}
  {s a t : Machine K S} {jobs : List (Job K)}

theorem trace_iff :
    Trace h launch valid s a jobs t ↔
      store launch s = some a ∧ Reactions.Runs (AsyncFromSync.engine model) a jobs t ∧
      valid t = true := by
  rw [Trace,LinearJobs.trace_iff,← Flow.Linear.runs_iff,Flow.Linear.store_iff]; rfl

theorem Trace.budget (proof : Trace h launch valid s a jobs t) (n : Nat) :
    (AsyncFromSync.engine model).run a n = some t ↔ jobs.length ≤ n :=
  LinearJobs.Trace.budget proof n

theorem Trace.unique {u v : Machine K S} {ys : List (Job K)}
    (proof : Trace h launch valid s a jobs t) (other : Trace h launch valid s u ys v) :
    a = u ∧ jobs = ys ∧ t = v :=
  LinearJobs.Trace.unique proof other

theorem Trace.quiet (proof : Trace h launch valid s a jobs t) : t.tasks.queue = [] :=
  LinearJobs.Trace.empty proof

def Checked (h : Handles f model) (launch : Command K S) (valid : Machine K S → Bool)
    (limit : Nat) (s t : Machine K S) :=
  ∃ a jobs, Trace h launch valid s a jobs t ∧ jobs.length ≤ limit

theorem checked_iff {n : Nat} :
    Checked h launch valid n s t ↔
      ∃ u js, store launch s = some u ∧ Reactions.Runs (AsyncFromSync.engine model) u js t ∧
        js.length ≤ n ∧ valid t = true := by
  constructor
  · rintro ⟨u,js,trace,bound⟩
    obtain ⟨init,drain,ok⟩ := trace_iff.mp trace
    exact ⟨u,js,init,drain,bound,ok⟩
  · rintro ⟨u,js,init,drain,bound,ok⟩
    exact ⟨u,js,trace_iff.mpr ⟨init,drain,ok⟩,bound⟩

end JsProof.Test262.FromSyncComposition
