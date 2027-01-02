import FlowTypedRangeMove
import ObjectTypedRangeEdition

/-! The 2025 walk starts at the last requested byte on overlap.
In 2026 the live byte count is computed before the overlap test.
They agree for a stable interval. Comparing their residual stores
after shrink requires choosing the edition explicitly. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedRanges
open Objects.TypedArrays
open Objects.TypedArrays.Transfer (Octets position lane)
open Objects.TypedArrays.Ranges (live Changed)
open Objects.ArrayRange (Copy)
open Objects.DataViews (Bytes)
open Linear (Code store store_trace)
variable {src dst : Octets} {h t : Bytes} {n len lo i : Nat} {v : View} {c : Copy}

def walk25 (v : View) (c : Copy) (len : Nat) : Code Bytes Unit :=
  let src := position v c.source
  let dst := position v c.target
  if Ranges.descendingFirst v c then
    if Ranges.lastAccessible v c len then descend src dst (c.count*v.element.bytes) 0
    else .done ()
  else TypedTransfer.moves src dst none (live c len*v.element.bytes)

def walk26 (v : View) (c : Copy) (len : Nat) : Code Bytes Unit :=
  let total := live c len*v.element.bytes
  move (position v c.source) (position v c.target) total total

theorem walk25_iff : Moves (walk25 v c len) h t ↔ Ranges.copy25 v c len h = t := by
  rw [Moves,store_trace,walk25,Ranges.copy25]
  dsimp only
  split
  · split
    · rw [descending,Option.some.injEq]
    · exact ⟨Option.some.inj,congrArg some⟩
  · rw [ascending,Option.some.injEq]

theorem walk26_iff : Moves (walk26 v c len) h t ↔ Ranges.copy26 v c len h = t := by
  rw [Moves,store_trace,walk26,Ranges.copy26]
  dsimp only
  rw [move_store,Option.some.injEq]

theorem stable (unchanged : live c len = c.count) :
    Moves (walk25 v c len) h t ↔ Moves (walk26 v c len) h t := by
  rw [walk25_iff,walk26_iff,Ranges.editions v c len h unchanged]

theorem clipped25 (reverse : Ranges.descendingFirst v c = true) (short : live c len < c.count) :
    Moves (walk25 v c len) h t ↔ h = t := by
  rw [walk25_iff,(Ranges.truncation25 reverse short).2]

theorem lanes26 (ok : Moves (walk26 v c len) h t) : Changed v c h (live c len) t := by
  cases walk26_iff.mp ok
  exact Ranges.placed26 v c len h

theorem changed_iff :
    Changed v c h (live c len) t ↔ ∃ u, Moves (walk26 v c len) h u ∧
      ∀ id pos, u id pos = t id pos := by
  constructor
  · intro changed
    exact ⟨_,walk26_iff.mpr rfl,Ranges.placed_unique (Ranges.placed26 ..) changed⟩
  · rintro ⟨u,ran,eq⟩
    have placement := lanes26 ran
    constructor
    · intro i lo hi
      have inside := placement.inside i lo hi
      unfold Transfer.Octets.cell at inside ⊢
      rw [← eq]
      exact inside
    · intro id pos outside
      exact (eq id pos).symm.trans (placement.outside id pos outside)

end JsProof.Flow.TypedRanges
