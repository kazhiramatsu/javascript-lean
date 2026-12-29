import Test262AsyncAtomicExpiryChain

/-!
After the last timeout an arbitrary notifier observes zero pending records. The original operation and receiver history are retained in the final heap.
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

def launch (w : WaitState S) : Thread S := ⟨⟨base,[]⟩,AsyncAtomicFast.newlyStarted,w⟩

theorem launched {w : WaitState S} (free : w.waiting key = []) : Valid (launch w) key :=
  ⟨AsyncAtomicFast.started,free,⟨[],rfl⟩⟩

theorem Chain.occurrence {s t : Thread S} (ok : Chain caller key s args xs t)
    (ready : Valid s key) (member : a ∈ args) :
    ∃ h k : Thread S, Valid h key ∧ Round caller key h a k := by
  induction ok with
  | empty => cases member
  | @report s x u rest ys t step _ ih =>
    cases member with
    | head => exact ⟨s,u,ready,step⟩
    | tail _ more =>
      obtain ⟨_,legal,valid⟩ := round ready caller x
      cases step.unique legal
      exact ih valid more

theorem Chain.converted {s t : Thread S} (ok : Chain caller key s args xs t)
    (ready : Valid s key) (member : a ∈ args) (v : View)
    (layout : AtomicImmediate.admitted v.layout = true) :
    ∃ h k : Thread S, Round caller key h a k ∧
      AtomicAccess.access .waitAsync v.layout.target AtomicCell.firstIndex () =
       (.ok ⟨v.layout.fixed.record,0,0⟩,()) ∧
      AtomicCell.integer (fmt v.layout) (v.word 0) = some 0 ∧
      Objects.Strings.toNumber ops h.realm a.input =
        some (.normal (.ofNat 1),record h.realm a) ∧
      AsyncAtomicDeadline.Finite 1 ∧
      AtomicImmediate.compared v.layout 0 = (inspected v.layout 0).reply.result ∧
      AtomicImmediate.choose (AtomicImmediate.compared v.layout 0)
        (inspected v.layout 0).reply.result (AtomicImmediate.clamp (.ofNat 1)) = none := by
  obtain ⟨h,k,valid,step⟩ := ok.occurrence ready member
  exact ⟨h,k,step,waited v layout valid.objects a⟩

structure FinishedWorker (caller key : Nat) (w : WaitState S) (args : List Arg)
    (texts : List Text) (t : Thread S) (endState : Ledger) : Prop where
  path : Chain caller key (launch w) args texts t
  done : Valid t key
  settled : t.ledger.settle 0 unit = some endState
  returned : endState.lookup 0 = some (.settled unit)
  delivered : ∀ i, i < args.length →
    endState.lookup (1+i) = some (.settled (message expired))
  empty : endState.queue = []
  clean : endState.unhandled = []

theorem finishes {w : WaitState S} (free : w.waiting key = []) (caller : Nat)
    (args : List Arg) :
    ∃ t endState, FinishedWorker caller key w args (outputs args) t endState := by
  obtain ⟨t,path,valid⟩ := chain (launched free) caller args
  let finish := t.ledger.notify 0 [] unit
  refine ⟨t,finish,path,valid,Async.State.settle_pending valid.active.openHandler _ rfl,
    t.ledger.put_here _ _,?_,?_,valid.active.clean⟩
  · intro i less
    have paid := path.result.2.paid i less
    have ne : 0 ≠ 1+i := by rw [Nat.add_comm]; exact Nat.zero_ne_add_one i
    exact (t.ledger.notify_preserves 0 (1+i) [] unit ne).trans paid
  · change t.ledger.queue ++ [] = []
    rw [valid.active.queue]
    rfl

theorem FinishedWorker.vacant {w : WaitState S} {t : Thread S}
    (ok : FinishedWorker caller key w args texts t endState) (parent : Nat)
    (limit : AtomicNotify.Count) :
    let (n,after) := AtomicNotify.notify parent key limit t.slots
    n = 0 ∧ after.extra = w.extra ∧ after.events = w.events ++ released 1 args ∧
      ∀ j, after.waiting j = t.slots.waiting j := by
  obtain ⟨empty,external,effects,others⟩ := AtomicNotify.vacant parent key limit t.slots ok.done.free
  exact ⟨empty,external.trans ok.path.result.2.state,effects.trans ok.path.result.2.events,others⟩

end JsProof.Test262.AsyncAtomicExpiry
