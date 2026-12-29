import Test262AtomicBatchQueue

/-!
The same readiness values permit early and late registrations. All counter changes can precede all waits in every modeled registration order. The status result only flows to the matching agent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)

open AtomicRetry (location block resume Ready Weave Clear Joint)

variable {k : Kind}

theorem addresses (k : Kind) (little : Bool) (id : Nat) :
    ((k.span little).word id).start = k.key ∧
    (k.span little).count.start = (location k.view.layout k.running).offset ∧
    AtomicAccess.access .add k.view.layout.target (AtomicViews.indexOf (.ofNat k.running)) () =
      (.ok (location k.view.layout k.running),()) ∧
    AtomicAccess.access .load k.view.layout.target (AtomicViews.indexOf (.ofNat k.running)) () =
      (.ok (location k.view.layout k.running),()) ∧
    AtomicAccess.access .wait k.view.layout.target (AtomicViews.indexOf (.ofNat k.location)) () =
      (.ok (location k.view.layout k.location),()) ∧
    k.notice.check k.view.layout = some (k.key,k.count.count) := by
  cases k with
  | labels x | nan x => cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | common | mixed => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem returns (k : Kind) (id : Nat) :
    AtomicRetry.delay (k.timeout id) = some .infinity ∧
    AtomicCell.integer k.view.format (k.view.word 0) = some 0 ∧
    ∃ r, block (id+1) .infinity k.view.layout 0 (inspected k.view.layout 0).reply.result =
      some r ∧ resume r (called id) = some (ascii "ok") ∧
      (∀ e t, resume r e = some t → e = called id ∧ t = ascii "ok") := by
  have d : AtomicRetry.delay (k.timeout id) = some .infinity := by
    cases k <;> cases id <;> rfl
  refine ⟨d,by cases k.view <;> rfl,⟨id+1,ascii "ok"⟩,?_,?_,?_⟩
  · cases k.view <;> rfl
  · exact ite_eq_left rfl
  · intro e t hit
    exact AtomicRetry.wake_only hit

theorem physical (k : Kind) (little : Bool) (schedule : Schedule k early late)
    (ready : Ready k.view k.agents.length 0 rs) (weave : Weave (early ++ late) rs actions) :
    ∃ t, Joint (k.span little) actions zeros t ∧
      Clear (k.span little) t ∧ (k.span little).count.read t = early.length + late.length := by
  rw [schedule.amount]
  exact weave.physical _ ready (bounded _).2

theorem ready (k : Kind) : ∃ rs, Ready k.view k.agents.length 0 rs := by
  cases k with
  | labels =>
    exact ⟨_,.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl) .seen)))⟩
  | common => exact ⟨_,.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl) .seen))⟩
  | nan => exact ⟨_,.add (of_decide_eq_true rfl) .seen⟩
  | mixed => exact ⟨_,.add (of_decide_eq_true rfl) (.add (of_decide_eq_true rfl) .seen)⟩

theorem possible (little : Bool) (schedule : Schedule k early late) :
    ∃ rs actions t, Ready k.view k.agents.length 0 rs ∧ Weave (early ++ late) rs actions ∧
      Joint (k.span little) actions zeros t ∧
      Clear (k.span little) t ∧ (k.span little).count.read t = k.agents.length := by
  obtain ⟨rs,start⟩ := ready k
  obtain ⟨t,run,endState⟩ :=
    physical k little schedule start (AtomicRetry.load_first (early ++ late) rs)
  rw [schedule.amount] at endState
  exact ⟨_,_,t,start,AtomicRetry.load_first _ _,run,endState⟩

end JsProof.Test262.AtomicBatch
