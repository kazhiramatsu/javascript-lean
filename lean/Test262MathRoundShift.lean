import Test262MathRoundWindow

/-!
For a negative non-tie, adding one half subtracts one half from the magnitude. Show the two integer offsets commute with that subtraction, then transfer the floor result across the second nearest operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Binary64 (units infinity unit)
open Decimal (scale lower rank)

theorem offset_sub {u H S : Nat} (enough : H ≤ u) (positive : 0 < H) (twice : H+H = S) :
    u+(H-1) = (u-H)+(S-1) := by
  rw [← twice,← Nat.add_sub_assoc positive,← Nat.add_sub_assoc (Nat.add_pos_left positive H),
    ← Nat.add_assoc,Nat.sub_add_cancel enough]

theorem offset_choice {u H S : Nat} (s : Bool)
    (enough : s = true → H ≤ u) (positive : 0 < H) (twice : H+H = S) :
    u+(if s then H-1 else H) = shiftedBy s u H + (if s then S-1 else 0) := by
  cases s
  · rfl
  · exact offset_sub (enough rfl) positive twice

theorem offset_same (s : Bool) (large : s = true → half < u) :
    u+bias true s = shift s u + bias false s :=
  offset_choice s (fun h => Nat.le_of_lt (large h)) half_pos half_twice

theorem stable (s : Bool) (bound : n ≤ 1000) (room : s = true → 6 ≤ n) :
    (inputUnits n + bias true s)/scale =
    (magnitude (shift s (inputUnits n)) 1 + bias false s)/scale := by
  have close := input_close bound
  rw [offset_same s (fun h => close.large (room h))]
  exact (close.shifted s room).stable (shift_small _ (close.small bound))
    (shifted_exact s bound room) s

end JsProof.Test262.MathRound
