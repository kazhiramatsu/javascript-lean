import FlowLinear
import FlowJobQueue

/-!
Run a request-free initialization plan, drain an actual FIFO using
request-free handlers and inspect the final state. Each dequeue uses a
VM request. Handlers may enqueue more work. The returned receipt includes
the first state and every dequeued job, including any new jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.LinearJobs
open Flow (Runs)
open Flow.Linear (effect)
variable {S J A : Type}

abbrev Code (S J : Type) := Flow.Plan S Unit (List J)

def component : Flow.Component S Empty Empty S Unit (List J) where
  view := id
  put _ := id
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

def embed (x : Flow.Linear.Code S A) : Code S J A := component.lift id x

theorem embed_iff {sys : Flow.System S Unit (List J)} {x : Flow.Linear.Code S A}
    {s t : S} {a : A} : Runs sys (embed x) s a t ↔ effect x s = some (a,t) := by
  have fit : component.Fits Flow.Linear.machine sys :=
    ⟨fun q => (nomatch q),fun q => nomatch q⟩
  rw [embed,fit.runs_iff,Flow.Linear.runs_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

structure Processor (S J : Type) where
  fifo : Reactions.Engine S J
  handle : J → Flow.Linear.Code S Unit
  job : ∀ j s t, effect (handle j) s = some ((),t) ↔ fifo.handle s j = some t

def scheduler (m : Processor S J) : QueueComposition.Scheduler S J Unit (List J) :=
  ⟨(),id,some,fun _ => rfl,fun j => embed (m.handle j)⟩

def expansion (m : Processor S J) (_ : Unit) := (scheduler m).dispatch m.fifo
abbrev machine (m : Processor S J) := Flow.plain (expansion m)

theorem installed (m : Processor S J) : (scheduler m).Fits m.fifo (machine m) :=
  ⟨fun _ => trivial,rfl,fun j s t => embed_iff.trans (m.job j s t)⟩

def driver (m : Processor S J) (init : Flow.Linear.Code S Unit)
    (accept : S → Bool) : Code S J (S × List J) :=
  (embed init).bind fun _ => .read fun first =>
    (scheduler m).drain.bind fun jobs => .read fun t =>
      if accept t then .done (first,jobs) else .blocked "terminal requirements"

def Trace (m : Processor S J) (init : Flow.Linear.Code S Unit) (accept : S → Bool)
    (s first : S) (jobs : List J) (t : S) : Prop :=
  Flow.VM.Trace (expansion m) (Flow.VM.start (driver m init accept) s)
    (Flow.VM.start (.done (first,jobs)) t)

variable {m : Processor S J} {init : Flow.Linear.Code S Unit} {accept : S → Bool}
  {s first t : S} {jobs : List J}

theorem trace_iff :
    Trace m init accept s first jobs t ↔
      effect init s = some ((),first) ∧ Reactions.Runs m.fifo first jobs t ∧ accept t = true := by
  rw [Trace,Flow.VM.execution_iff,driver,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,start,more⟩
    obtain ⟨history,v,drain,last⟩ := Runs.bind_iff.mp (Runs.read_iff.mp more)
    rw [Runs.read_iff] at last
    split at last
    · rename_i ok
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
      cases eq
      exact ⟨embed_iff.mp start,(installed m).exact.mp drain,ok⟩
    · cases last
  · rintro ⟨start,ran,ok⟩
    refine ⟨(),first,embed_iff.mpr start,.read (Runs.bind_iff.mpr
      ⟨jobs,t,(installed m).exact.mpr ran,?_⟩)⟩
    rw [Runs.read_iff,ite_eq_left ok]
    exact .done

theorem Trace.empty (h : Trace m init accept s first jobs t) : m.fifo.queue t = [] :=
  (trace_iff.mp h).2.1.empty

theorem Trace.unique {other : List J} {next u : S} {test : S → Bool}
    (a : Trace m init accept s first jobs t) (b : Trace m init test s next other u) :
    first = next ∧ jobs = other ∧ t = u := by
  obtain ⟨x,left,_⟩ := trace_iff.mp a
  obtain ⟨y,right,_⟩ := trace_iff.mp b
  cases Option.some.inj (x.symm.trans y)
  exact ⟨rfl,left.deterministic right⟩

theorem Trace.budget (h : Trace m init accept s first jobs t) (n : Nat) :
    m.fifo.run first n = some t ↔ jobs.length ≤ n := by
  have ran := (trace_iff.mp h).2.1
  constructor
  · exact fun r => (ran.budget n).mp ⟨_,r⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact ran.replay extra

end JsProof.Test262.LinearJobs
