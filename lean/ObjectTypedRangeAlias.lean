import ObjectTypedRangeEdition
import ObjectTypedWindowBounds

/-!
A window's copyWithin translates to a move on its parent storage.
This preserves exact element words for either endian order. Bytes
before the window, after the destination or on any other block are
unchanged. A stable length admits both editions of copyWithin.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Ranges
open ArrayRange (Copy)
open Window (Span)
open Transfer (position lane)
open DataViews (Bytes)

def translate (base : Nat) (c : Copy) : Copy :=
  ⟨base + c.source,base + c.target,c.count⟩

theorem location (cut : Span) (v : View) (i : Nat) :
    position (cut.view v) i = position v (cut.first+i) := by
  unfold position Span.view Span.offset
  dsimp only
  rw [Nat.add_mul,Nat.add_assoc]

theorem translated {cut : Span} {v : View} {c : Copy} {n : Nat} {h t : Bytes}
    (moved : Changed (cut.view v) c h n t) : Changed v (translate cut.first c) h n t := by
  unfold Changed at moved
  rw [location,location] at moved
  exact moved

theorem copied_at (cut : Span) (v : View) (c : Copy) (len : Nat) (h : Bytes)
    (le : Bool) (i : Nat) :
    (lane v le i).read (copy (cut.view v) c len h) =
      (lane v le (original (translate cut.first c) (live c len) i)).read h :=
  read_original (translated (copy_placed (cut.view v) c len h)) le i

theorem before_window (cut : Span) (v : View) (c : Copy) (len : Nat) (h : Bytes)
    (le : Bool) (i : Nat) (earlier : i < cut.first) :
    (lane v le i).read (copy (cut.view v) c len h) = (lane v le i).read h :=
  retained (translated (copy_placed (cut.view v) c len h)) le
    (.inl (Nat.lt_of_lt_of_le earlier (Nat.le_add_right _ _)))

theorem stable_transfer {n : Nat} {c : Copy} (full : live c n = c.count)
    (v : View) (h : Bytes) :
    copy25 v c n h = copy v c n h ∧ copy26 v c n h = copy v c n h := by
  refine ⟨full25 full,?_⟩
  rw [copy26,copy,full]
end JsProof.Objects.TypedArrays.Ranges
