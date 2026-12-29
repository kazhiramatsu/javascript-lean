import Test262AtomicTimeout

/-!
Four disjoint atomic spans. The readiness counter and both wait words leave the marker at zero. Reuse the common agent word interleaving for both byte orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)

def view (big : Bool) : View := if big then .words else .cells

def width (big : Bool) := (view big).format.width

def span (big little : Bool) (i : Nat) :=
  (view big).layout.fixed.span little i

def notice : AtomicRetry.Notice := ⟨.nat 0,.omitted⟩

theorem indexed (big : Bool) :
    let v := view big
    let atIndex := fun op i => AtomicAccess.access op v.layout.target (AtomicViews.indexOf (.ofNat i)) ()
    let result := fun i => (Except.ok (AtomicRetry.location v.layout i),())
    atIndex .add 2 = result 2 ∧ atIndex .load 2 = result 2 ∧
    atIndex .wait 0 = result 0 ∧ atIndex .wait 1 = result 1 ∧
    atIndex .store 3 = result 3 ∧ atIndex .load 3 = result 3 ∧
    notice.check v.layout = some (0,.unlimited) ∧
    (AtomicRetry.location v.layout 1).offset = width big ∧
    AtomicCell.integer v.format (v.word 0) = some 0 ∧
    AtomicRetry.delay none = some .infinity ∧
    AtomicRetry.delay (some (.number (.ofNat 1000))) = some (.positive (.ofNat 1000)) := by
  cases big <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,AtomicTimeout.clamp_long.1⟩

theorem distinct (big : Bool) : width big ≠ 0 := by cases big <;> decide

theorem apart (big little : Bool) :
    (span big little 0).Apart (span big little 1) ∧
    (span big little 2).Apart (span big little 0) ∧
    (span big little 2).Apart (span big little 1) ∧
    (span big little 2).Apart (span big little 3) ∧
    (span big little 3).Apart (span big little 0) ∧
    (span big little 3).Apart (span big little 1) ∧
    (span big little 3).Apart (span big little 2) := by
  cases little <;> cases big <;>
    exact ⟨.inr (.inl (by decide)),.inr (.inr (by decide)),.inr (.inr (by decide)),
      .inr (.inl (by decide)),.inr (.inr (by decide)),.inr (.inr (by decide)),
      .inr (.inr (by decide))⟩

def cells (big little : Bool) : AtomicRetry.Cells (view big) Bool where
  word := fun other => span big little (if other then 1 else 0)
  count := span big little 2
  width := by cases big <;> rfl
  aligned := by intro x; cases big <;> cases x <;> rfl
  separate := by
    intro other
    cases other
    · exact (apart big little).2.1
    · exact (apart big little).2.2.1

theorem ready (big : Bool) : ∃ rs, Ready (view big) 4 0 rs :=
  ⟨_,.add (by decide) (.add (by decide) (.add (by decide) (.add (by decide) .seen)))⟩

theorem counted (big little : Bool) (poll : Ready (view big) 4 0 rs)
    (steps : Weave waits rs ops) :
    ∃ t, Joint (cells big little) ops zeros t ∧ Clear (cells big little) t ∧
      (span big little 2).read t = 4 ∧ (span big little 3).read t = 0 := by
  have initial : (cells big little).count.read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  obtain ⟨t,serial,counter⟩ :=
    poll.serial (by decide) _ (cells big little).width initial
  obtain ⟨run,clean⟩ := steps.commit (cells big little) serial poll.ordered
    (fun _ => Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)
  exact ⟨_,run,clean,counter,
    (serial.frame (apart big little).2.2.2.1).trans
      (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)⟩

end JsProof.Test262.AtomicWatch
