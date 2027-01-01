import FlowAsyncGetterRoute
import FlowLinearJobs
import Test262AsyncGeneratorGetter

/-!
Prepare the settled native promise, define its own constructor and start
the appropriate generator client. Drain reactions in FIFO order before
testing the host verdict. An unhandled rejection is a returned state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGetterComposition
open AsyncGeneratorGetter
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def beginClient (p : Script) (c : Client) : Code Context Packet :=
  match p.position with
  | .unopened => rejectRequest c p.source.message 1
  | .completed _ => .done (c,[.alloc,on 0 2,.alloc,on 2 3,fulfil 0 Async.undef])
  | .yielding .. => .done (c,[.alloc,.alloc,fulfil 2 Async.undef,on 2 1,
      .alloc,on 1 3,.alloc,on 3 4,.alloc,deliver 4 5])

theorem begin_eq (p c s) :
    effect (beginClient p c) s = (p.begin c).map (fun out => (out,s)) := by
  rw [beginClient,AsyncGeneratorGetter.Program.begin]
  cases p.position with
  | unopened => exact reject_eq _ _ _ _
  | _ => rfl

def start (p : Script) : Code Context Unit :=
  (isolate {} (sequence p.prepare)).bind fun (_,prepared) =>
    .read fun _ => fetch (configure p.source.message) fun h =>
      .write ⟨prepared,{heap := h}⟩ ((beginClient p {heap := h}).bind install)

theorem start_eq (p s) : effect (start p) s = p.launch.map (Prod.mk ()) := by
  rw [start,Flow.Linear.sequence,Flow.Linear.isolate_eq,sequence_eq,
    AsyncGeneratorGetter.Program.launch]
  cases execute {} p.prepare with
  | none => rfl
  | some prepared =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [effect,configured]
    dsimp only [fetch,Bind.bind,Option.bind]
    rw [effect,Flow.Linear.sequence,begin_eq]
    cases p.begin {heap := installed} with
    | none => rfl
    | some => exact install_eq _ _

def processor (p : Script) : LinearJobs.Processor Context Job where
  fifo := p.engine
  handle := next p
  job j s t := by
    rw [next_eq]
    change _ ↔ handle p s j = some t
    cases handle p s j with
    | none => constructor <;> intro h <;> cases h
    | some => constructor <;> intro h <;> cases h <;> rfl

def Drain (p : Script) (jobs : List Job) (t : Context) (accept : Context → Bool) : Prop :=
  ∀ seed, ∃ first, LinearJobs.Trace (processor p) (start p) accept seed first jobs t

abbrev Returned (p : Script) (jobs : List Job) (t : Context) :=
  Drain p jobs t (fun _ => true)

variable {p : Script} {jobs : List Job} {t : Context}

theorem returned_iff : Returned p jobs t ↔ p.Execution jobs t := by
  constructor
  · intro run
    obtain ⟨first,ran⟩ := run t
    obtain ⟨a,b,_⟩ := LinearJobs.trace_iff.mp ran
    rw [start_eq] at a
    refine ⟨first,?_,b⟩
    cases h : p.launch <;> rw [h] at a <;> cases a <;> rfl
  · rintro ⟨s,setup,history⟩ seed
    exact ⟨s,LinearJobs.trace_iff.mpr ⟨by rw [start_eq,setup]; rfl,history,rfl⟩⟩

def Trace (p : Script) (jobs : List Job) (t : Context) : Prop :=
  Drain p jobs t (fun final => decide (final.world.verdict = .complete))

theorem accepted_iff : Trace p jobs t ↔ Returned p jobs t ∧ t.world.verdict = .complete := by
  constructor
  · intro ok
    refine ⟨?_,?_⟩
    · intro seed
      obtain ⟨first,h⟩ := ok seed
      obtain ⟨a,b,_⟩ := LinearJobs.trace_iff.mp h
      exact ⟨first,LinearJobs.trace_iff.mpr ⟨a,b,rfl⟩⟩
    · obtain ⟨_,h⟩ := ok t
      exact of_decide_eq_true (LinearJobs.trace_iff.mp h).2.2
  · rintro ⟨ret,ok⟩ seed
    obtain ⟨first,h⟩ := ret seed
    obtain ⟨a,b,_⟩ := LinearJobs.trace_iff.mp h
    exact ⟨first,LinearJobs.trace_iff.mpr ⟨a,b,decide_eq_true ok⟩⟩

theorem trace_iff : Trace p jobs t ↔ Evidence p jobs t := by
  rw [accepted_iff]
  constructor
  · rintro ⟨run,ok⟩
    have seen := returned_iff.mp run
    obtain ⟨_,_,ev⟩ := AsyncGeneratorGetter.Program.evidence ⟨jobs,t,seen,ok⟩
    obtain ⟨rfl,rfl⟩ := seen.unique ev.execution
    exact ev
  · intro ev
    exact ⟨returned_iff.mpr ev.execution,ev.result.status⟩

theorem unobserved (run : Returned p jobs t) (invalid : p.eligible = false) :
    t.world.verdict = .unhandled ∧ t.client.heap = installed ∧
      t.world.tasks.unhandled = [3] ∧ t.world.host.reports = [] := by
  have post := (returned_iff.mp run).post.2
  rw [AsyncGeneratorGetter.Program.Post,invalid,ite_eq_right Bool.false_ne_true] at post
  exact post

theorem total (p : Script) : ∃ t, Returned p p.jobs t ∧ p.Post t := by
  obtain ⟨t,run,ok⟩ := p.total
  exact ⟨t,returned_iff.mpr run,ok⟩

end JsProof.Test262.AsyncGetterComposition
