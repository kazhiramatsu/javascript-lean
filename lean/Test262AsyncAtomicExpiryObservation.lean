import Test262AsyncAtomicExpiryRun

/-!
The consumer can notify only after receipt of the final timeout report. The resulting count is zero for any notifying agent, independently of arrival order relative to polls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicExpiry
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
open AsyncAtomicAgent (Work Ledger Job queue message unit value)
open AsyncAtomicNotify (Prototypes Exposed Present WaitState add sleeper)

theorem truthy (member : x ∈ outputs args) : x = expired ∧ (Datum.text x).truth = true := by
  induction args with
  | nil => cases member
  | cons a rest ih =>
    cases member with
    | head => exact ⟨rfl,rfl⟩
    | tail _ mem => exact ih mem

structure Observed (p : Program) (little : Bool) (trace : List Event) (last : Mail) : Prop where
  sent : AtomicAgent.sent trace = p.checks
  delivered : last.received = p.checks
  reports : ∀ x ∈ last.received, x = expired ∧ (Datum.text x).truth = true
  worker : ∀ (S : Type) (child parent key : Nat) (w : WaitState S), w.waiting key = [] →
    ∃ t endState, FinishedWorker child key w p.args (AtomicAgent.sent trace) t endState ∧
      t.realm.extra = history p.args ∧
      let (n,after) := AtomicNotify.notify parent key p.post.limit.count t.slots
      n = p.post.expected ∧ after.extra = w.extra ∧ after.events = w.events ++ released 1 p.args ∧
      ∀ k, after.waiting k = t.slots.waiting k
  memory : ∃ h, Together p.view.format (p.view.data little) (p.view.counter little)
      (AtomicAgent.timeline p.view (accesses p.view p.args) (AsyncAtomicAgent.extra trace)) zeros h ∧
    (p.view.data little).read h = 0 ∧ (p.view.counter little).read h = 1
  parent : ∃ s b t out, AsyncAtomicAgent.Started p.view s ∧
    AsyncAtomicFast.Receiving s (AsyncAtomicAgent.availability true trace) last.received b t ∧
    AsyncAtomicFast.Complete t (AsyncAtomicAgent.postcheck p.post.expected 0) b out ∧
    out.calls = [unit] ∧ out.ledger.queue = [] ∧ out.ledger.unhandled = []

theorem Runs.observed (ok : Runs strict p out) (little : Bool)
    (walk : Steps (initial out) trace last) (done : Finished last) :
    Observed p little trace last := by
  have got := AtomicAgent.received_all walk done
  have sentAll := AtomicAgent.published walk done
  have size := AsyncAtomicAgent.arrival_length walk true
  change 0 + _ = _ at size
  rw [Nat.zero_add] at size
  have used : last.received ≠ [] := by rw [got,ok.same]; exact ok.used
  obtain ⟨s,b,t,result,path,received,complete⟩ := AsyncAtomicFast.finish p.view size used unit rfl
  refine ⟨sentAll.trans ok.same,got.trans ok.same,?_,?_,
    merged p little walk done (ok.representative walk done),
    ⟨s,b,t,result,path,received,?_,complete.calls,complete.empty,complete.clean⟩⟩
  · rw [got,worker_iff.mp ok.worker]
    exact fun _ mem => truthy mem
  · intro S worker parent key w free
    obtain ⟨u,final,okWorker⟩ := ok.worker S worker key w free
    rw [sentAll,ok.notify p.post rfl]
    exact ⟨u,final,okWorker,okWorker.path.result.2.calls,okWorker.vacant parent _⟩
  · rw [AsyncAtomicAgent.postcheck,ite_eq_left (ok.notify p.post rfl)]
    exact complete

end JsProof.Test262.AsyncAtomicExpiry
