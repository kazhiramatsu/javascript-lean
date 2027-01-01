import FlowLinearJobs

/-!
The synchronous result selects a queue processor at runtime. Its context
travels on each drain request, including recursively issued requests.
The receipt contains the context, the exact store at this handoff, and
the complete FIFO history. A budget supplied by the source profile is
checked against the history of the completed run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.LinearJobs.Launch
open Flow (Runs)
open Flow.Linear (effect)

variable {C J S A : Type}

abbrev Task (S C J : Type) := Flow.Plan S C (List J)

def narrow : Flow.Component S Empty Empty S C (List J) where
  view := id
  put _ := id
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

def embed (x : Flow.Linear.Code S A) : Task S C J A := narrow.lift id x

theorem embed_iff {sys : Flow.System S C (List J)} {x : Flow.Linear.Code S A}
    {s t : S} {a : A} : Runs sys (embed x) s a t ↔ effect x s = some (a,t) := by
  have fit : narrow.Fits Flow.Linear.machine sys :=
    ⟨fun q => (nomatch q),fun q => nomatch q⟩
  rw [embed,fit.runs_iff,Flow.Linear.runs_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

def scheduler (proc : C → Processor S J) (c : C) : QueueComposition.Scheduler S J C (List J) :=
  ⟨c,id,some,fun _ => rfl,fun j => embed ((proc c).handle j)⟩

def expand (proc : C → Processor S J) (c : C) :=
  (scheduler proc c).dispatch (proc c).fifo

theorem installed (proc : C → Processor S J) (c : C) :
    (scheduler proc c).Fits (proc c).fifo (Flow.plain (expand proc)) :=
  ⟨fun _ => trivial,rfl,fun j s t => embed_iff.trans ((proc c).job j s t)⟩

def run (op : Flow.Linear.Code S C) (proc : C → Processor S J)
    (limit : C → S → Nat) : Task S C J (C × S × List J) :=
  (embed op).bind fun c => .read fun first =>
    (scheduler proc c).drain.bind fun jobs =>
      if jobs.length ≤ limit c first then .done (c,first,jobs)
      else .blocked "job count over profile budget"

def Trace (op : Flow.Linear.Code S C) (proc : C → Processor S J) (limit : C → S → Nat)
    (s : S) (c : C) (u : S) (jobs : List J) (t : S) :=
  Flow.VM.Trace (expand proc) (Flow.VM.start (run op proc limit) s)
    (Flow.VM.start (.done (c,u,jobs)) t)

variable {op : Flow.Linear.Code S C} {proc : C → Processor S J} {limit : C → S → Nat}
  {s u t : S} {c : C} {jobs : List J}

theorem trace_iff : Trace op proc limit s c u jobs t ↔
    effect op s = some (c,u) ∧ Reactions.Runs (proc c).fifo u jobs t ∧
      jobs.length ≤ limit c u := by
  rw [Trace,Flow.VM.execution_iff,run,Runs.bind_iff]
  constructor
  · rintro ⟨actual,v,setup,more⟩
    obtain ⟨xs,w,drain,done⟩ := Runs.bind_iff.mp (Runs.read_iff.mp more)
    split at done
    · rename_i le
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp done
      cases eq
      exact ⟨embed_iff.mp setup,(installed proc _).exact.mp drain,le⟩
    · cases done
  · rintro ⟨setup,drain,le⟩
    refine ⟨c,u,embed_iff.mpr setup,.read (Runs.bind_iff.mpr
      ⟨jobs,t,(installed proc c).exact.mpr drain,?_⟩)⟩
    rw [ite_eq_left le]
    exact .done

theorem Trace.unique {c' : C} {u' t' : S} {xs : List J}
    (a : Trace op proc limit s c u jobs t) (b : Trace op proc limit s c' u' xs t') :
    c = c' ∧ u = u' ∧ jobs = xs ∧ t = t' := by
  obtain ⟨x,left,_⟩ := trace_iff.mp a
  obtain ⟨y,right,_⟩ := trace_iff.mp b
  cases Option.some.inj (x.symm.trans y)
  exact ⟨rfl,rfl,left.deterministic right⟩

theorem Trace.budget (a : Trace op proc limit s c u jobs t) (n : Nat) :
    (proc c).fifo.run u n = some t ↔ jobs.length ≤ n := by
  have h := (trace_iff.mp a).2.1
  constructor
  · exact fun r => (h.budget n).mp ⟨_,r⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.replay extra

end JsProof.Test262.LinearJobs.Launch
