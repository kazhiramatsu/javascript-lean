import FlowAsyncClassAllService

/-! The VM dispatches class requests and a general queue scheduler.
    A full history contains the payloads and positions of both chains.
    Erasing those payloads recovers the phase-indexed execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncClassAll (Phase)
variable {s t : Machine} {expected : List Datum}

def engine (expected : List Datum) : Reactions.Engine Machine Turn where
  queue s := s.active.ledger.queue
  pop s := s.setJobs s.active.ledger.queue.tail
  handle s task := AsyncClassAll.service expected s task.1 task.2

def scheduler (expected : List Datum) : QueueComposition.Scheduler Machine Turn Request Response where
  signal := .inr ()
  pack := .inr
  unpack | .inr history => some history | _ => none
  reply _ := rfl
  handle := handler expected

def expansion (expected : List Datum) : Flow.Expansion Machine Request Response
  | .inl q => active.lift active.pack (batchVM.expand q)
  | .inr () => (scheduler expected).dispatch (engine expected)

abbrev vm (expected : List Datum) := Flow.plain (expansion expected)

theorem active_fits : active.Fits batchVM (vm expected) :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem installed (expected : List Datum) :
    (scheduler expected).Fits (engine expected) (vm expected) :=
  ⟨fun _ => trivial,rfl,fun job _ _ => handler_exact active_fits expected job⟩

def phase (job : Turn) := job.1.phase

theorem popped {j : Work} {r : Async.Outcome} {rest : List Turn}
    (head : s.active.ledger.queue = (j,r) :: rest) :
    (engine expected).handle ((engine expected).pop s) (j,r) =
      AsyncClassAll.service expected (s.setJobs rest) j r := by
  change AsyncClassAll.service _ (s.setJobs s.active.ledger.queue.tail) _ _ = _
  rw [head,List.tail_cons]

theorem scheduled {history : List Turn} (trace : Reactions.Runs (engine expected) s history t) :
    AsyncClassAll.Runs expected s (history.map phase) t ∧ t.active.ledger.queue = [] := by
  induction trace with
  | idle empty => exact ⟨.done,empty⟩
  | @next w _ _ task rest _ head run _ ih =>
    obtain ⟨j,r⟩ := task
    have q : w.active.ledger.queue = (j,r) :: rest := head
    rw [popped q] at run
    refine ⟨.next ?_ ih.1,ih.2⟩
    rw [AsyncClassAll.advance,q]
    have same : (j.phase == j.phase) = true := beq_iff_eq.mpr rfl
    simpa only [phase,same,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def] using run

theorem drained {labels : List Phase} (trace : AsyncClassAll.Runs expected s labels t)
    (empty : t.active.ledger.queue = []) :
    ∃ history, Reactions.Runs (engine expected) s history t ∧ history.map phase = labels := by
  induction trace with
  | done => exact ⟨[],.idle empty,rfl⟩
  | next first _ ih =>
    obtain ⟨job,r,rest,head,rfl,run⟩ := AsyncClassAll.advance_fifo first
    obtain ⟨tail,trace,rfl⟩ := ih empty
    refine ⟨(job,r) :: tail,.next head ?_ trace,rfl⟩
    rw [popped head]
    exact run

theorem queue_iff {labels : List Phase} :
    (∃ history, Runs (vm expected) (scheduler expected).drain s history t ∧
      history.map phase = labels) ↔
      AsyncClassAll.Runs expected s labels t ∧ t.active.ledger.queue = [] := by
  constructor
  · rintro ⟨history,trace,rfl⟩
    exact scheduled ((installed _).exact.mp trace)
  · rintro ⟨trace,empty⟩
    obtain ⟨history,run,eq⟩ := drained trace empty
    exact ⟨_,(installed _).exact.mpr run,eq⟩

end JsProof.Test262.AsyncClassAllComposition
