import FlowLinear
import Test262ModuleResourceExit

/-!
The pending method promise occupies index zero. A primitive await
allocates its own slot and installs the continuation on that slot. Only
the finish job may release the client after the last method resume.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ResourceQueue
open Test262 Test262.ModuleResource Test262.ModuleResource.Queue Values
open Flow (Runs)
open Flow.Linear (Code effect machine runs_iff sequence action)

variable {s t : Ledger} {v : Datum} {job : Job} {o : Test262.Async.Outcome}
  {waits : List Nat}

def update (f : Ledger → Option Ledger) : Code Ledger Unit :=
  .action (fun q => (f q).map (Prod.mk ())) "unsupported disposal reaction"

theorem update_iff {f : Ledger → Option Ledger} :
    Runs machine (update f) s () t ↔ f s = some t := by
  rw [update,Runs.action_iff]
  cases f s with
  | none => constructor <;> intro bad <;> cases bad
  | some a => constructor <;> intro eq <;> cases eq <;> rfl

def register (v : Datum) (job : Job) : Code Ledger Unit :=
  .read fun q =>
    let i := q.fresh
    .write q.alloc ((update (fun a => a.settle i (completed v))).bind fun _ =>
      update (fun a => a.subscribe i job))

theorem register_iff : Runs machine (register v job) s () t ↔ paused s v job = some t := by
  rw [register,Runs.read_iff,Runs.write_iff,Runs.bind_iff,paused]
  constructor
  · rintro ⟨_,mid,fire,sub⟩
    rw [update_iff.mp fire]
    exact update_iff.mp sub
  · intro h
    obtain ⟨mid,fire,sub⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨(),mid,update_iff.mpr fire,update_iff.mpr sub⟩

def take (job : Job) (o : Test262.Async.Outcome) :=
  update fun q => resume q job o

def Drained (s : Ledger) (v : Datum) : Prop :=
  s.queue = [(.finish,completed v)] ∧ s.unhandled = [] ∧
    ∃ t, Runs machine (take .finish (completed v)) s () t ∧ t.queue = [] ∧ t.unhandled = []

theorem drained_iff : Drained s v ↔ Released s v := by
  constructor
  · rintro ⟨queue,quiet,last,run,idle,ok⟩
    exact ⟨queue,quiet,last,update_iff.mp run,idle,ok⟩
  · rintro ⟨queue,quiet,last,run,idle,ok⟩
    exact ⟨queue,quiet,last,update_iff.mpr run,idle,ok⟩

def Resumes : List Nat → Ledger → Ledger → Prop
  | [],s,t => Rest s [.finish] ∧ s = t
  | n :: ns,s,t =>
    Rest s [.finish] ∧
    ∃ q u, Runs machine (register (.number (.ofNat n)) .method) s () q ∧
      Waiting q n ∧ Runs machine (take .method (number n)) q () u ∧ Resumes ns u t

theorem resumes_iff : Resumes waits s t ↔ Reactions s waits t := by
  constructor
  · induction waits generalizing s with
    | nil => rintro ⟨idle,rfl⟩; exact .nil idle
    | cons n ns ih =>
      rintro ⟨rest,q,u,pause,ready,run,more⟩
      exact .cons rest (register_iff.mp pause) ready (update_iff.mp run) (ih more)
  · intro h
    induction h with
    | nil rest => exact ⟨rest,rfl⟩
    | cons rest pause ready run _ more =>
      exact ⟨rest,_,_,register_iff.mpr pause,ready,update_iff.mpr run,more⟩

theorem resume_count (h : Resumes waits s t) :
    Rest t [.finish] ∧ t.fresh = s.fresh + waits.length :=
  (resumes_iff.mp h).quiet

theorem no_early_finish {n : Nat} (h : Waiting s n) :
    ¬ Runs machine (take .finish (completed .undef)) s () t := by
  intro run
  have eq := update_iff.mp run
  rw [(Queue.no_early_finish h).1] at eq
  cases eq

def Immediate (v : Datum) : Prop :=
  ∃ q, Runs machine (register v .finish) {} () q ∧ Drained q v

theorem immediate_iff : Immediate v ↔ ∃ q, paused {} v .finish = some q ∧ Released q v := by
  constructor
  · rintro ⟨q,run,done⟩; exact ⟨q,register_iff.mp run,drained_iff.mp done⟩
  · rintro ⟨q,run,done⟩; exact ⟨q,register_iff.mpr run,drained_iff.mpr done⟩

def Finished : List Nat → Prop
  | [] => Immediate .undef
  | n :: ns =>
    ∃ a q v s t,
      Runs machine (register (.number (.ofNat n)) .method) Queue.start () a ∧
      Runs machine (update (fun z => z.subscribe 0 .finish)) a () q ∧ Waiting q n ∧
      Runs machine (take .method (number n)) q () v ∧ Resumes ns v s ∧ Rest s [.finish] ∧
      Runs machine (update (fun z => z.settle 0 (completed .undef))) s () t ∧
      t.lookup 0 = some (.settled (completed .undef)) ∧ Drained t .undef

theorem finished_iff : Finished waits ↔ Queue.Completes waits := by
  constructor
  · cases waits with
    | nil =>
      intro h
      obtain ⟨q,run,done⟩ := immediate_iff.mp h
      exact .now run done
    | cons n ns =>
      rintro ⟨a,q,v,s,t,pause,sub,ready,go,more,rest,resolve,hit,done⟩
      exact .later (register_iff.mp pause) (update_iff.mp sub) ready (update_iff.mp go)
        (resumes_iff.mp more) rest (update_iff.mp resolve) hit (drained_iff.mp done)
  · intro h
    cases h with
    | now run done => exact immediate_iff.mpr ⟨_,run,done⟩
    | later pause sub ready go more rest resolve hit done =>
      exact ⟨_,_,_,_,_,register_iff.mpr pause,update_iff.mpr sub,ready,update_iff.mpr go,
        resumes_iff.mpr more,rest,update_iff.mpr resolve,hit,drained_iff.mpr done⟩

end JsProof.JSCert.Registered.ResourceQueue
