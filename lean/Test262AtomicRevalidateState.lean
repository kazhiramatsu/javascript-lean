import Test262AtomicRevalidateHooks

/-!
The three shrinks and restoration are actual resize operations on byte memory. Resizing retains every surviving byte. The extension zeroes the entire span shared by the two successful final calls even when the original bytes were arbitrary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRevalidate
open Objects.TypedArrays (Element View Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)
open AtomicCell (Step Call Log)
open TypedArrayResize (format reallocate ZeroBlock)
open TypedArrayStates (bufferId)
open TypedArraySetup (Extent)

def shrink (e : Element) (q : Stage) (h : Bytes) :=
  reallocate (q.extent e.bytes) ((q.extent e.bytes).resize (q.after e.bytes) true) h

theorem resized (e : Element) (q : Stage) :
    (q.extent e.bytes).resize (q.after e.bytes) true = (true,q.resized e.bytes) := by
  cases q <;> cases e <;> rfl

theorem prefix_preserved (e : Element) (q : Stage) (h : Bytes) (i : Nat) :
    (i < min (q.before e.bytes) (q.after e.bytes) →
      shrink e q h bufferId i = h bufferId i) ∧
    (∀ id, id ≠ bufferId → shrink e q h id i = h id i) := by
  rw [shrink,resized]
  have steps := TypedArrayResize.retained (q.extent e.bytes) (q.resized e.bytes) h i
  exact ⟨steps.1,steps.2.2⟩

def shrunken (e : Element) (h : Bytes) : Bytes :=
  shrink e .first (shrink e .second (shrink e .fixed h))

def restored (e : Element) (h : Bytes) : Bytes :=
  reallocate (Stage.first.resized e.bytes)
    ((Stage.first.resized e.bytes).resize (4*e.bytes) true) (shrunken e h)

theorem restored_zero (e : Element) (zero : ZeroBlock h) :
    ZeroBlock (restored e h) :=
  TypedArrayResize.zero_resize
    (TypedArrayResize.zero_resize (TypedArrayResize.zero_resize
      (TypedArrayResize.zero_resize zero _ _) _ _) _ _) _ _

theorem restored_fresh (e : Element) (h : Bytes) (above : e.bytes-1 ≤ i) (inside : i < 4*e.bytes) :
    restored e h bufferId i = 0 := by
  rw [restored,(Stage.order e.bytes).2.2.2.1]
  exact (TypedArrayResize.retained _ _ _ _).2.1 above inside

def span (e : Element) (little : Bool) : Span :=
  ⟨bufferId,3*e.bytes,e.bytes,little⟩

theorem same_slot (e : Element) (little : Bool) :
    (Stage.restoreFixed.location e).offset = (span e little).start ∧
    (Stage.restoreAuto.location e).offset = (span e little).start ∧
    (span e little).start + (span e little).width = 4*e.bytes ∧
    (span e little).width = (format e).width :=
  ⟨rfl,rfl,(Nat.succ_mul 3 e.bytes).symm,(TypedArrayResize.codec e).1.symm⟩

/-- Even a nonzero initial payload cannot affect the common final cell.
It lies entirely in the extension produced by the last resize. -/
theorem clean_slot (e : Element) (little : Bool) (h : Bytes) :
    (span e little).read (restored e h) = 0 := by
  have zero : (span e little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  refine Eq.trans ?_ zero
  apply Objects.DataViews.pack_congr
  intro j inside
  change j < e.bytes at inside
  change restored e h bufferId (3*e.bytes+j) = 0
  apply restored_fresh
  · have le : e.bytes ≤ 3*e.bytes := by
      rw [Nat.mul_comm]
      exact Nat.le_mul_of_pos_right e.bytes (by decide)
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans le (Nat.le_add_right _ _))
  · rw [Nat.succ_mul 3]
    exact Nat.add_lt_add_left inside _

end JsProof.Test262.AtomicRevalidate
