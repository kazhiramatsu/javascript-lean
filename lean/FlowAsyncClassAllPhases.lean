import FlowAsyncClassAllQueue
import FlowSeries

/-! Stop and resume at arbitrary phase boundaries. Each segment checks
    the head of the actual FIFO before entering exactly that handler. -/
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

def step (expected : List Datum) (label : Phase) : Code Unit :=
  .read fun s =>
    match s.active.ledger.queue with
    | [] => .blocked "phase after quiescence"
    | (job,r) :: rest =>
      check (job.phase == label) (.write (s.setJobs rest) (handler expected (job,r)))

theorem step_iff {label : Phase} : Runs (vm expected) (step expected label) s () t ↔
    AsyncClassAll.advance expected s label = some t := by
  have exactStep : Done (vm expected) (step expected label) s
      (AsyncClassAll.advance expected s label) := by
    apply Goes.read
    rw [AsyncClassAll.advance]
    cases s.active.ledger.queue with
    | nil => exact Goes.blocked
    | cons task more =>
      obtain ⟨job,r⟩ := task
      apply Goes.check
      exact Goes.write (handler_exact active_fits _ _)
  exact exactStep

def Segment (expected : List Datum) (s : Machine) (labels : List Phase) (t : Machine) :=
  Flow.VM.Trace (expansion expected)
    (Flow.VM.start (Flow.Series.compile (step expected) labels) s)
    (Flow.VM.start (.done ()) t)

theorem segment_iff {labels : List Phase} :
    Segment expected s labels t ↔ AsyncClassAll.Runs expected s labels t := by
  rw [Segment,Flow.VM.execution_iff,← AsyncClassAll.drain_iff]
  induction labels generalizing s with
  | nil => rw [Flow.Series.empty,AsyncClassAll.drain,Option.some.injEq]
  | cons label more ih =>
    rw [Flow.Series.cons,AsyncClassAll.drain]
    constructor
    · rintro ⟨u,head,tail⟩
      rw [step_iff.mp head]
      exact ih.mp tail
    · intro ok
      obtain ⟨u,head,tail⟩ := AsyncElements.bindSome ok
      exact ⟨u,step_iff.mpr head,ih.mpr tail⟩

theorem append {first rest : List Phase} :
    Segment expected s (first ++ rest) t ↔
      ∃ u, Segment expected s first u ∧ Segment expected u rest t :=
  Flow.Series.trace_append

theorem full_iff {labels : List Phase} :
    (∃ history, Runs (vm expected) (scheduler expected).drain s history t ∧
      history.map phase = labels) ↔
      Segment expected s labels t ∧ t.active.ledger.queue = [] := by
  rw [segment_iff,queue_iff]

end JsProof.Test262.AsyncClassAllComposition
