import FlowAsyncElementsHandler

/-! A recursive queue request dispatches a real handler after each pop.
    Its trace contains the full outcomes and promise references. Only
    the scheduled-label comparison projects those outcomes away. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Job)
variable {sig : Signal} {s t : World}

def engine (sig : Signal) : Reactions.Engine World Turn where
  queue w := w.ledger.queue
  pop w := update w {w.ledger with queue := w.ledger.queue.tail}
  handle w task := AsyncElements.consume sig.act w task.1 task.2

def scheduler (sig : Signal) : QueueComposition.Scheduler World Turn Request Response where
  signal := .inr sig
  pack := .inr
  unpack | .inr history => some history | _ => none
  reply _ := rfl
  handle := handler sig

def expansion : Flow.Expansion World Request Response
  | .inl q => classes.lift classes.pack (ClassFlow.expand q)
  | .inr sig => (scheduler sig).dispatch (engine sig)

abbrev vm := Flow.plain expansion

theorem class_fits : classes.Fits machine vm :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem installed (sig : Signal) : (scheduler sig).Fits (engine sig) vm :=
  ⟨fun _ => trivial,rfl,fun job _ _ => handler_exact class_fits sig job⟩

theorem popped {j : Job} {r : Async.Outcome} {rest : List Turn}
    (head : s.ledger.queue = (j,r) :: rest) :
    (engine sig).handle ((engine sig).pop s) (j,r) =
      AsyncElements.consume sig.act (update s {s.ledger with queue := rest}) j r := by
  change AsyncElements.consume _ (update s {s.ledger with queue := s.ledger.queue.tail}) _ _ = _
  rw [head,List.tail_cons]

theorem scheduled {history : List Turn} (trace : Reactions.Runs (engine sig) s history t) :
    AsyncElements.Runs sig.act s (history.map Prod.fst) t ∧ t.ledger.queue = [] := by
  induction trace with
  | idle empty => exact ⟨.nil,empty⟩
  | @next w _ _ task rest _ head run _ ih =>
    obtain ⟨j,r⟩ := task
    have q : w.ledger.queue = (j,r) :: rest := head
    rw [popped q] at run
    refine ⟨.cons ?_ ih.1,ih.2⟩
    rw [AsyncElements.advance,q]
    have same : (j == j) = true := beq_iff_eq.mpr rfl
    simpa only [update,same,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def] using run

theorem drained {labels : List Job} (trace : AsyncElements.Runs sig.act s labels t)
    (empty : t.ledger.queue = []) :
    ∃ history, Reactions.Runs (engine sig) s history t ∧ history.map Prod.fst = labels := by
  induction trace with
  | nil => exact ⟨[],.idle empty,rfl⟩
  | cons first _ ih =>
    obtain ⟨r,rest,head,run⟩ := AsyncElements.advance_fifo first
    obtain ⟨tail,trace,rfl⟩ := ih empty
    refine ⟨(_,r) :: tail,.next head ?_ trace,rfl⟩
    rw [popped head]
    exact run

theorem queue_iff {labels : List Job} :
    (∃ history, Runs vm (scheduler sig).drain s history t ∧ history.map Prod.fst = labels) ↔
      AsyncElements.Runs sig.act s labels t ∧ t.ledger.queue = [] := by
  constructor
  · rintro ⟨history,trace,rfl⟩
    exact scheduled ((installed _).exact.mp trace)
  · rintro ⟨trace,empty⟩
    obtain ⟨history,run,eq⟩ := drained trace empty
    exact ⟨_,(installed _).exact.mpr run,eq⟩

end JsProof.Test262.AsyncElementsComposition
