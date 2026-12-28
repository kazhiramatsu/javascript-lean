import ObjectRegExpPoints
import Test262NumericText

/-! ECMA-262 (2025) §22.2.5.1.1. Short hexadecimal escapes use two
lowercase digits including zero padding. UnicodeEscape uses four. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEscape
open Values (Text)
open Test262

def hex (d : Nat) := if d < 10 then d + 48 else d + 87
def byte (u : Nat) : Text := [hex (u / 16),hex (u % 16)]
def word (u : Nat) : Text := byte (u / 256) ++ byte (u % 256)

def readByte (a b : Nat) : Option Nat := do
  let high ← NumericText.digit 16 a
  let low ← NumericText.digit 16 b
  return 16 * high + low

def readWord (a b c d : Nat) : Option Nat := do
  let high ← readByte a b
  let low ← readByte c d
  return 256 * high + low

theorem hex_bound (ok : d < 16) : hex d < 103 := by
  rw [hex]
  split
  next small => exact Nat.lt_trans (Nat.add_lt_add_right small 48) (by decide)
  next => exact Nat.add_lt_add_right ok 87

theorem hex_exact (ok : d < 16) : NumericText.digit 16 (hex d) = some d := by
  rw [hex]
  split
  next small =>
    have num : 48 ≤ d + 48 ∧ d + 48 ≤ 57 :=
      ⟨Nat.le_add_left _ _,Nat.le_of_lt_succ (Nat.add_lt_add_right small 48)⟩
    simp only [NumericText.digit,ite_eq_left num,Nat.add_sub_cancel,ite_eq_left ok]
  next large =>
    have low : 97 ≤ d + 87 := Nat.add_le_add_right (Nat.le_of_not_gt large) 87
    have upper : d + 87 ≤ 102 := Nat.le_of_lt_succ (Nat.add_lt_add_right ok 87)
    have no : ¬(48 ≤ d + 87 ∧ d + 87 ≤ 57) :=
      fun h => Nat.not_le_of_gt (show 57 < 97 by decide) (Nat.le_trans low h.2)
    have cap : ¬(65 ≤ d + 87 ∧ d + 87 ≤ 70) :=
      fun h => Nat.not_le_of_gt (show 70 < 97 by decide) (Nat.le_trans low h.2)
    simp only [NumericText.digit,ite_eq_right no,ite_eq_right cap,
      ite_eq_left (And.intro low upper),Nat.add_sub_cancel,ite_eq_left ok]

theorem byte_exact (ok : u < 256) :
    readByte (hex (u / 16)) (hex (u % 16)) = some u := by
  rw [readByte,hex_exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr ok),
    hex_exact (Nat.mod_lt _ (by decide))]
  change some (16 * (u / 16) + u % 16) = _
  rw [Nat.div_add_mod]

theorem word_exact (ok : u < 65536) :
    readWord (hex (u / 256 / 16)) (hex (u / 256 % 16))
      (hex (u % 256 / 16)) (hex (u % 256 % 16)) = some u := by
  rw [readWord,byte_exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr ok),
    byte_exact (Nat.mod_lt _ (by decide))]
  change some (256 * (u / 256) + u % 256) = _
  rw [Nat.div_add_mod]

end JsProof.Objects.RegExpEscape
