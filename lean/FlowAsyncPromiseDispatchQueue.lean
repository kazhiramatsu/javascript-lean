import FlowAsyncPromiseDispatchDelivery

/-!
The head job determines both the handler and the payload. The requested
phase restricts which head may run. A prefix proof needs no successful
assertions and leaves the complete remaining queue available to the tail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseDispatchComposition
open AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work Batch)
open AsyncLedger (Step)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

open AsyncPromiseIter (Phase undef)
open AsyncLedger (settleAt)

def inspect (f : File) (counts : Counts) (r : Outcome) : Body Unit :=
  .read fun b => insist (b.batch.inspected.isNone && b.batch.verdict.isNone) <|
    (decision f counts r).bind fun v =>
      fetch (publish f.route v r) fun p =>
        (settleAt focus 1 p.1).bind fun _ =>
          .read fun t => .write {t with batch := {t.batch with
            inspected := some r,verdict := some v,notices := t.batch.notices ++ p.2}} (.done ())

theorem inspect_eq (f : File) (c : Counts) (r : Outcome) (b : Loop) :
    store (inspect f c r) b = b.inspect f c r := by
  rw [inspect,Flow.Linear.store_read,Loop.inspect]
  cases b.batch.inspected.isNone && b.batch.verdict.isNone with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.store_bind,decision_eq]
    change _ = (publish f.route (f.decision c b.seen r) r >>= _)
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases publish f.route (f.decision c b.seen r) r with
    | none => rfl
    | some p =>
      obtain ⟨child,msg⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind,fetch]
      rw [Flow.Linear.store_then,settled]
      cases b.batch.ledger.settle 1 child <;> rfl

def report (r : Outcome) : Body Unit :=
  .read fun _ => fetch (hostNotice r) fun ok =>
    (settleAt focus 2 undef).bind fun _ =>
      .read fun b => .write {b with batch := {b.batch with
        notices := b.batch.notices ++ [ok]}} (.done ())

theorem report_eq (r : Outcome) (b : Loop) :
    store (report r) b = b.report r := by
  rw [report,Flow.Linear.store_read,Loop.report]
  cases hostNotice r with
  | none => rfl
  | some ok =>
    rw [fetch,Flow.Linear.store_then,settled]
    cases b.batch.ledger.settle 2 undef <;> rfl

def performJob (f : File) (c : Counts) : Work → Outcome → Body Unit
  | .element i n child,r => deliver f.operation i n child r
  | .inspect,r => inspect f c r
  | .report,r => report r

theorem perform_eq (f : File) (c : Counts) (j : Work) (r : Outcome) (b : Loop) :
    store (performJob f c j r) b = perform f c b j r := by
  cases j with
  | element i n child => exact deliver_eq f.operation i n child r b
  | inspect => exact inspect_eq f c r b
  | report => exact report_eq r b

def next (f : File) (c : Counts) (p : Phase) : Body Unit :=
  .read fun b =>
    match b.batch.ledger.queue with
    | [] => .blocked "the FIFO has no head"
    | (task,r)::tail =>
      insist (task.phase == p) (.write (b.shift tail) (performJob f c task r))

theorem next_eq (f : File) (c : Counts) (p : Phase) (b : Loop) :
    store (next f c p) b = advance f c b p := by
  rw [next,Flow.Linear.store_read,advance]
  cases b.batch.ledger.queue with
  | nil => rfl
  | cons j tail =>
    obtain ⟨task,r⟩ := j
    dsimp only
    cases task.phase == p with
    | false => rfl
    | true => exact perform_eq f c task r (b.shift tail)

def queue (f : File) (c : Counts) := Flow.Series.compile (next f c)

theorem queue_eq (f : File) (c : Counts) (ps : List Phase) (b : Loop) :
    store (queue f c ps) b = drain f c b ps := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    change store ((next f c p).bind fun _ => queue f c ps) b = _
    rw [Flow.Linear.store_then,next_eq,drain]
    cases advance f c b p with
    | none => rfl
    | some t => exact ih t

theorem queue_iff {f : File} {c : Counts} {ps : List Phase} {b t : Loop} :
    Flow.VM.Trace expansion (Flow.VM.start (queue f c ps) b) (Flow.VM.start (.done ()) t) ↔
      Runs f c b ps t := by
  rw [Flow.Linear.store_trace,queue_eq,drain_iff]

theorem split {f : File} {c : Counts} {xs ys : List Phase} {b t : Loop} :
    Runs f c b (xs++ys) t ↔ ∃ u, Runs f c b xs u ∧ Runs f c u ys t := by
  rw [← queue_iff,queue,Flow.Series.trace_append]
  constructor
  · rintro ⟨u,left,right⟩; exact ⟨u,queue_iff.mp left,queue_iff.mp right⟩
  · rintro ⟨u,left,right⟩; exact ⟨u,queue_iff.mpr left,queue_iff.mpr right⟩

end JsProof.Test262.AsyncPromiseDispatchComposition
