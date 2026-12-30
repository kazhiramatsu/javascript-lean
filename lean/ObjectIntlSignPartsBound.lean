import ObjectIntlSignPartsArrays

/-!
The bounded body contributes at most three parts. Currency placement and
sign punctuation add at most two each. This bound is independent of the
resolution of locales, of the operand and of all digit contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SignParts
open Sign (Data Style Display Operand Parts partition middle numeral decorate priced Pattern)
open Relative (Part)

def rows (ps : Parts) := ps.map record

theorem inside (d s x) : (middle d s x).length ≤ 3 := by
  cases x with
  | nan | infinity => exact of_decide_eq_true rfl
  | finite b n =>
    rw [middle,numeral]
    split <;> exact of_decide_eq_true rfl

theorem increase (d : Data) (s : Style) {ps : Parts} (small : ps.length ≤ 3) :
    (priced d s ps).length ≤ 5 := by
  unfold priced
  dsimp only
  split
  · split
    · rw [List.length_append]; exact Nat.add_le_add_right small 2
    · exact Nat.le_trans (Nat.succ_le_succ small) (by decide)
  · exact Nat.le_trans small (by decide)

theorem wrap (d s p) {ps : Parts} (small : ps.length ≤ 5) :
    (decorate d s p ps).length ≤ 7 := by
  cases p with
  | zero => exact Nat.le_trans small (by decide)
  | positive => exact Nat.le_trans (Nat.succ_le_succ small) (by decide)
  | negative =>
    rw [decorate]
    split
    · rw [List.length_cons,List.length_append];exact Nat.add_le_add_right small 2
    · exact Nat.le_trans (Nat.succ_le_succ small) (by decide)

theorem short (d s m x) : (rows (partition d s m x)).length ≤ 7 := by
  rw [rows,List.length_map]
  exact wrap _ _ _ (increase d s (inside d s x))

theorem bounded (d s m x) : (rows (partition d s m x)).length ≤ Arrays.maxLength :=
  Nat.le_trans (short d s m x) (by decide)

end JsProof.Objects.Intl.SignParts
