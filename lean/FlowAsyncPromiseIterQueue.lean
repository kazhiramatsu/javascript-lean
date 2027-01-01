import FlowAsyncPromiseIterHandler

/-! A single scheduler handles all four combinators. Every transition
    pops the head, preserving FIFO effects and the original iterator log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

variable {f : File} {s t : World}

def phase (job : Turn) := job.1.phase

def engine (f : File) : Reactions.Engine World Turn where
  queue s := s.ledger.queue
  pop s := ⟨s.effects,s.batch.shift s.ledger.queue.tail⟩
  handle s job :=
    (AsyncPromiseIter.perform f s.effects s.batch job.1 job.2).map (World.mk s.effects)

def scheduler (f : File) : QueueComposition.Scheduler World Turn Unit (List Turn) where
  signal := ()
  pack := id
  unpack := some
  reply _ := rfl
  handle := handler f

def expansion (f : File) : Flow.Expansion World Unit (List Turn) :=
  fun _ => (scheduler f).dispatch (engine f)

abbrev vm (f : File) := Flow.plain (expansion f)

theorem installed (f : File) : (scheduler f).Fits (engine f) (vm f) := by
  refine ⟨fun _ => trivial,rfl,?_⟩
  intro job s t
  change Runs (vm f) (handler f job) s () t ↔ Option.map (World.mk s.effects)
    (AsyncPromiseIter.perform f s.effects s.batch job.1 job.2) = some t
  rw [handler_exact]
  constructor
  · rintro ⟨b,eq,rfl⟩
    rw [eq]; rfl
  · cases got : AsyncPromiseIter.perform f s.effects s.batch job.1 job.2 with
    | none => intro h; cases h
    | some b => intro h; cases h; exact ⟨_,rfl,rfl⟩

theorem popped {task : Work} {r : Async.Outcome} {tail : List Turn}
    (head : s.ledger.queue = (task,r)::tail) :
    (engine f).handle ((engine f).pop s) (task,r) = some t ↔
      AsyncPromiseIter.perform f s.effects (s.batch.shift tail) task r = some t.batch ∧
        t.effects = s.effects := by
  change Option.map (World.mk s.effects)
    (AsyncPromiseIter.perform f s.effects (s.batch.shift s.ledger.queue.tail) task r) = _ ↔ _
  rw [head,List.tail_cons]
  cases AsyncPromiseIter.perform f s.effects (s.batch.shift tail) task r with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some b =>
    obtain ⟨log,after⟩ := t
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨ok,same⟩
      change log = s.effects at same
      cases same
      cases ok
      rfl

theorem scheduled {history : List Turn} (trace : Reactions.Runs (engine f) s history t) :
    AsyncPromiseIter.Runs f s.effects s.batch (history.map phase) t.batch ∧
      t.effects = s.effects ∧ t.ledger.queue = [] := by
  induction trace with
  | idle empty => exact ⟨.done,rfl,empty⟩
  | @next w u _ job tail _ top run _ ih =>
    obtain ⟨task,r⟩ := job
    have h : w.batch.ledger.queue = (task,r)::tail := top
    obtain ⟨done,same⟩ := (popped (s := w) h).mp run
    rw [same] at ih
    refine ⟨.next ?_ ih.1,ih.2⟩
    rw [AsyncPromiseIter.advance,h]
    have yes : (task.phase == task.phase) = true := beq_iff_eq.mpr rfl
    simpa only [phase,yes,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def] using done

theorem drained {log : Log} {b after : Batch} {labels : List Phase}
    (trace : AsyncPromiseIter.Runs f log b labels after) (empty : after.ledger.queue = []) :
    ∃ history, Reactions.Runs (engine f) ⟨log,b⟩ history ⟨log,after⟩ ∧
      history.map phase = labels := by
  induction trace with
  | done => exact ⟨[],.idle empty,rfl⟩
  | next first _ ih =>
    obtain ⟨task,r,rest,head,rfl,run⟩ := AsyncPromiseIter.advance_fifo first
    obtain ⟨tail,trace,rfl⟩ := ih empty
    refine ⟨(task,r) :: tail,.next head ?_ trace,rfl⟩
    apply (popped (s := ⟨log,_⟩) (task := task) (r := r) (tail := rest) head).mpr
    exact ⟨run,rfl⟩

theorem queue_iff {labels : List Phase} :
    (∃ history, Runs (vm f) (scheduler f).drain s history t ∧ history.map phase = labels) ↔
      AsyncPromiseIter.Runs f s.effects s.batch labels t.batch ∧
        t.effects = s.effects ∧ t.ledger.queue = [] := by
  constructor
  · rintro ⟨history,trace,rfl⟩
    exact scheduled ((installed _).exact.mp trace)
  · obtain ⟨start,b⟩ := s
    obtain ⟨final,t⟩ := t
    rintro ⟨trace,same,empty⟩
    change final = start at same
    cases same
    obtain ⟨history,run,eq⟩ := drained trace empty
    exact ⟨_,(installed _).exact.mpr run,eq⟩

end JsProof.Test262.AsyncPromiseIterComposition
