import Test262AsyncAtomicFastBatch
import Test262AsyncAtomicFastWorker
import Test262AsyncAtomicFastDrain

/-!
Match the native worker and parent queues against the same finite FIFO mailbox history. Both callback results settle and all reports reach their checked destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

structure Child where
  context : Context
  actions : List Report
  deriving Repr, Lean.ToExpr

structure Program where
  view : View
  child : Child
  checks : List Text
  post : AtomicAgent.Notice
  deriving Repr, Lean.ToExpr

def run (_strict : Bool) (p : Program) : Option (List Sent) := do
  let out ← batch p.view p.child.context p.child.actions
  guard (decide (messages out = p.checks ∧ p.checks ≠ []))
  guard (AtomicAgent.validNotice (some p.post))
  pure out

structure Runs (_strict : Bool) (p : Program) (out : List Sent) : Prop where
  worker : Batch p.view p.child.context p.child.actions out
  same : messages out = p.checks
  used : p.checks ≠ []
  notify : AtomicAgent.CorrectNotice (some p.post)

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    obtain ⟨_,code,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,notice,ok⟩ := unpack ok
    cases ok
    obtain ⟨same,used⟩ := of_decide_eq_true (GeneratorMeta.guarded same)
    exact ⟨batch_iff.mp code,same,used,AtomicAgent.notice_iff.mp (GeneratorMeta.guarded notice)⟩
  · intro ok
    rw [run,batch_iff.mpr ok.worker]
    dsimp only [Bind.bind,Option.bind]
    rw [AtomicAgent.notice_iff.mpr ok.notify,decide_eq_true
      (show messages out = p.checks ∧ p.checks ≠ [] from ⟨ok.same,ok.used⟩)]
    rfl

structure Observed (p : Program) (rs : List Sent) (little : Bool)
    (trace : List Event) (last : Mail) : Prop where
  sent : AtomicAgent.sent trace = p.checks
  delivered : last.received = p.checks
  reports : ∀ x ∈ last.received, x = ascii "timed-out" ∧ (Datum.text x).truth = true
  worker : ∃ w, Worker newlyStarted rs (AtomicAgent.sent trace) w ∧ Left w (1 + suspensions rs)
  memory : ∃ h, Together p.view.format (p.view.data little) (p.view.counter little)
      (AtomicAgent.timeline p.view (accesses p.view rs) (AsyncAtomicAgent.extra trace)) zeros h ∧
    (p.view.data little).read h = 0 ∧ (p.view.counter little).read h = 1
  parent : ∃ s b t out, AsyncAtomicAgent.Started p.view s ∧
    Receiving s (AsyncAtomicAgent.availability true trace) last.received b t ∧
    Complete t (AsyncAtomicAgent.postcheck p.post.expected 0) b out ∧ out.calls = [unit] ∧
    out.ledger.queue = [] ∧ out.ledger.unhandled = []

theorem Runs.observed (ok : Runs strict p rs) (little : Bool)
    (walk : Steps (initial (messages rs)) trace last) (done : Finished last) :
    Observed p rs little trace last := by
  have got := AtomicAgent.received_all walk done
  have sentAll := AtomicAgent.published walk done
  have size := AsyncAtomicAgent.arrival_length walk true
  change 0 + _ = _ at size
  rw [Nat.zero_add] at size
  have used : last.received ≠ [] := by rw [got,ok.same]; exact ok.used
  obtain ⟨w,worker,left⟩ := worker_total started rs
  obtain ⟨s,b,t,out,path,received,complete⟩ := finish p.view size used unit rfl
  refine ⟨sentAll.trans ok.same,got.trans ok.same,?_,⟨w,?_,left⟩,
    ok.worker.shared little walk done (representative p.view walk done),
    ⟨s,b,t,out,path,received,?_,complete.calls,complete.empty,complete.clean⟩⟩
  · rw [got]
    exact fun _ mem => ok.worker.truthy mem
  · rw [sentAll]
    exact worker
  · rw [AsyncAtomicAgent.postcheck,ite_eq_left (ok.notify p.post rfl)]
    exact complete

end JsProof.Test262.AsyncAtomicFast
