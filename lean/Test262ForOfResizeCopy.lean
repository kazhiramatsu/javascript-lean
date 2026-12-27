import Test262ForOfResizeSeed

/-!
The ES2025 resize relation preserves whole elements in the
retained prefix and clears every newly exposed byte. The one-resize
condition is explicit. Shrinking twice followed by growth need not
preserve data that was discarded by the first shrink.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)
open JsProof.Objects.DataViews (pack pack_congr pack_zero zeros)

variable {e : Element} {little : Bool} {b k : Block} {n i : Nat}

theorem sameBytes (pre : (i+1)*e.bytes ≤ b.size) (post : (i+1)*e.bytes ≤ n)
    (ok : Objects.Resizable.Resize 0 b n true (true,k)) :
    load e little i k = load e little i b := by
  obtain ⟨_,_,_,_,prefixBytes,_⟩ := ok.copied
  apply congrArg (format e).decode
  change pack (k.data 0) little (i*e.bytes) e.bytes =
    pack (b.data 0) little (i*e.bytes) e.bytes
  apply pack_congr
  intro j lt
  have bound : i*e.bytes+j < (i+1)*e.bytes := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left lt _
  exact prefixBytes _ (Nat.lt_of_lt_of_le bound (Nat.le_min.mpr ⟨pre,post⟩))

theorem grownBytes (pre : b.size ≤ i*e.bytes) (post : (i+1)*e.bytes ≤ n)
    (ok : Objects.Resizable.Resize 0 b n true (true,k)) :
    load e little i k = .primitive (scalar e 0) := by
  obtain ⟨_,_,_,_,_,newBytes⟩ := ok.copied
  have all : pack (k.data 0) little (i*e.bytes) e.bytes =
      pack (zeros 0) little (i*e.bytes) e.bytes := by
    apply pack_congr
    intro j lt
    have bound : i*e.bytes+j < (i+1)*e.bytes := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left lt _
    exact newBytes _ (Nat.le_trans pre (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le bound post)
  rw [pack_zero (bytes := zeros) (fun _ => rfl)] at all
  change (format e).decode (pack (k.data 0) little (i*e.bytes) e.bytes) = _
  rw [all,zero]

/-- A shrink cutting off part of an element does not expose the
partial bytes. Only whole elements fit the postcondition. -/
theorem stored_after (image : Image e little b) (old : b.size = 10*e.bytes)
    (ok : Objects.Resizable.Resize 0 b n true (true,k)) :
    Image e little k := by
  intro i room
  rw [ok.copied.2.2.1] at room
  by_cases lt : i < 10
  · have pre : (i+1)*e.bytes ≤ b.size := by
      rw [old]
      exact Nat.mul_le_mul_right _ lt
    exact (sameBytes pre room ok).trans (image i pre)
  · have high : b.size ≤ i*e.bytes := by
      rw [old]
      exact Nat.mul_le_mul_right _ (Nat.le_of_not_lt lt)
    rw [sample,ite_eq_right lt]
    exact grownBytes high room ok

end JsProof.Test262.ForOf.Resize
