import FlowResizeTypedNextSelect

/-! A live call captures the index before reading the new witness
length. Increment before selecting, close before publishing done.
No observable method lookup participates in the length read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedIteration
open Objects (ObjectId Heap)
open Objects.Iteration
open Objects.Iteration.Indexed (Layout Cells World Answer)
open Objects.TypedArrays (Witness)
open Linear (Code machine effect sequence fetch)
variable {S : Type} {p : Layout} {w t : World S} {wt : Witness} {cells : Cells} {i : ObjectId}

def progress (p : Layout) (cells : Cells) (n : Nat) (k : Indexed.Kind)
    (len : Nat) : Code (World S) ObjectId :=
  if len ≤ Objects.ArraySearch.limit then
    if n < len then .read fun w =>
      .write (Indexed.advance w n) <|
        (pick p cells n k).bind fun v => publish p v false
    else .read fun w => .write (Indexed.stopped w) (publish p .undef true)
  else .blocked "excessive length"

theorem progress_eq (p : Layout) (wt : Witness) (cells : Cells) (n k len) (w : World S) :
    effect (progress p cells n k len) w =
      Indexed.perform (Indexed.fromView p wt cells) wt.id n k len w := by
  rw [progress,Indexed.perform]
  by_cases ok : len ≤ Objects.ArraySearch.limit
  · rw [ite_eq_left ok,ite_eq_left ok]
    by_cases before : n < len
    · rw [ite_eq_left before,ite_eq_left before,effect,effect,sequence,pick_eq p wt]
      cases Indexed.select (Indexed.fromView p wt cells) wt.id n (Indexed.advance w n) k with
      | none => rfl
      | some out =>
        obtain ⟨v,t⟩ := out
        exact publish_eq p v false t
    · rw [ite_eq_right before,ite_eq_right before,effect,effect]
      exact publish_eq p .undef true (Indexed.stopped w)
  · rw [ite_eq_right ok,ite_eq_right ok]; rfl

def live (p : Layout) (wt : Witness) (cells : Cells) : Code (World S) ObjectId :=
  .read fun w => fetch wt.length (progress p cells w.cursor.index w.cursor.kind)

theorem live_eq (src : w.cursor.source = some wt.id) (p : Layout) (cells : Cells) :
    effect (live p wt cells) w = Indexed.next (Indexed.fromView p wt cells) w := by
  rw [live,effect,Linear.lookup,Indexed.next,src]
  dsimp only [Indexed.fromView]
  rw [ite_eq_left rfl]
  cases wt.length with
  | none => rfl
  | some len => exact progress_eq p wt cells _ _ len w

end JsProof.Flow.TypedIteration
