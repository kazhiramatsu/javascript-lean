import Test262RegExpSequencePreserve

/-! Attach a Script binding to every cursor in the array comparison
loop. The successful guard yields a safe Number increment. The final
false guard leaves the bound unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open Values (Number)
open TopLevel (Env globalWrite)
open StringScripts (World)
open RegExpSweep (Bound Increment Separate num)
open RegExpArray (Pair Iterated Compared guardAt)
open RegExpExecArguments (Saw)

structure Frame (x : Names) (p : Pair) (e : Env) (i : Nat) : Prop where
  separate : Separate x
  obtained : Bound e x.s (.object p.actual)
  desired : Bound e x.r (.object p.expected)
  cursor : Bound e x.k (num i)

theorem Frame.advance (f : Frame x p e i) (safe : i+1 ≤ 2^53) :
    Increment x e (globalWrite e x.k (num (i+1))) i ∧
    Frame x p (globalWrite e x.k (num (i+1))) (i+1) := by
  obtain ⟨written,count⟩ := f.cursor.write (num (i+1))
  refine ⟨⟨f.cursor.read,⟨Number.natural_exact (Nat.le_of_succ_le safe),?_⟩,written⟩,
    f.separate,f.obtained.keep f.separate.2.1 _,f.desired.keep f.separate.2.2 _,count⟩
  rw [Number.natural_exact safe,Nat.succ_mul]

inductive Driven (x : Names) (h : World) (p : Pair) (n : Nat) : Env → Nat → Env → Prop where
  | stop : Frame x p e n → Saw h p.expected Assign.lengthKey (.number (.ofNat n)) →
      guardAt n n = false → Driven x h p n e n e
  | step : Frame x p e i → Saw h p.expected Assign.lengthKey (.number (.ofNat n)) →
      guardAt i n = true → Compared h p (Assign.indexKey i) → Increment x e u i →
      Driven x h p n u (i+1) t → Driven x h p n e i t

theorem progress (ok : Iterated h p n i) : i ≤ n := by
  induction ok with
  | done => exact Nat.le_refl _
  | step _ _ _ _ ih => exact Nat.le_of_succ_le ih

theorem loop (ok : Iterated h p n i) (size : n ≤ Arrays.maxLength) (frame : Frame x p e i) :
    ∃ t, Driven x h p n e i t ∧ Frame x p t n := by
  induction ok generalizing e with
  | done saw stop => exact ⟨e,.stop frame saw stop,frame⟩
  | step saw yes item more ih =>
    have step := Nat.le_trans (progress more) (Nat.le_trans size (show Arrays.maxLength ≤ 2^53 by decide))
    obtain ⟨inc,next⟩ := frame.advance step
    obtain ⟨t,rest,last⟩ := ih next
    exact ⟨t,.step frame saw yes item inc rest,last⟩

end JsProof.Test262.RegExpSequence
