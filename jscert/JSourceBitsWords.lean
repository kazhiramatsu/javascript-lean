import JSourceBitsControls

/-! Unsigned words with a signed-integer carrier at the Coq boundary.
The theorem statement pairs are checked in source_bits.py. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values

def Bits.word (x : Binary64) : Int := Int.ofNat x.toNat
def Bits.readWord (w : Int) : Binary64 := UInt64.ofNat w.toNat

theorem Bits.range64 (n : Binary64) :
    0 ≤ Bits.word n ∧ Bits.word n < 2 ^ (52 + 11 + 1 : Nat) := by
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (UInt64.toNat_lt n)⟩

theorem Bits.read_word (n : Binary64) : Bits.readWord (Bits.word n) = n := by
  exact UInt64.ofNat_toNat

theorem Bits.word_read (w : Int) (h : 0 ≤ w ∧ w < 2 ^ (52 + 11 + 1 : Nat)) :
    Bits.word (Bits.readWord w) = w := by
  have lt : w.toNat < 2^64 := (Int.toNat_lt h.1).mpr h.2
  simp only [Bits.word, Bits.readWord, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
  exact Int.toNat_of_nonneg h.1

theorem Bits.word_eq (x y : Binary64) : Bits.word x = Bits.word y ↔ x = y := by
  exact ⟨fun h => by simpa only [Bits.read_word] using congrArg Bits.readWord h, congrArg _⟩

theorem Bits.int_truth_word (e : External Binary64) (x : Binary64) :
    convert_number_to_bool e x = true ↔
      ¬(Bits.word x = Bits.word e.zero ∨ Bits.word x = Bits.word e.neg_zero ∨
        Bits.word x = Bits.word e.nan) := by
  simp only [Bits.word_eq, Bits.truth_word]

theorem Bits.int_strict_word (e : External Binary64) (x y : Binary64) :
    strict_equality_test e (Bits.val x) (Bits.val y) = true ↔
      ¬(Bits.word x = Bits.word e.nan) ∧ ¬(Bits.word y = Bits.word e.nan) ∧
        (Bits.word x = Bits.word y ∨
         (Bits.word x = Bits.word e.zero ∧ Bits.word y = Bits.word e.neg_zero) ∨
         (Bits.word x = Bits.word e.neg_zero ∧ Bits.word y = Bits.word e.zero)) := by
  simp only [Bits.word_eq, Bits.strict_word, ne_eq]

theorem Bits.int_same_word (e : External Binary64)
    (nz : ¬(Bits.word e.zero = Bits.word e.neg_zero)) (x y : Binary64) :
    same_value e (Bits.val x) (Bits.val y) ↔ Bits.word x = Bits.word y := by
  rw [Bits.word_eq] at nz
  rw [Bits.word_eq, Bits.same_word nz]

theorem Bits.int_payloads : Bits.word Bits.q0 = 9221120237041090560 ∧
    Bits.word Bits.q1 = 9221120237041090561 := by
  decide +kernel

theorem Bits.int_different_payloads (e : External Binary64)
    (nz : ¬(Bits.word e.zero = Bits.word e.neg_zero)) :
    ¬same_value e (Bits.val Bits.q0) (Bits.val Bits.q1) := by
  exact Bits.different_payloads e (fun eq => nz (congrArg Bits.word eq))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Bits.range64
#print axioms JsProof.JSCert.Source.Bits.read_word
#print axioms JsProof.JSCert.Source.Bits.word_read
#print axioms JsProof.JSCert.Source.Bits.word_eq
#print axioms JsProof.JSCert.Source.Bits.int_truth_word
#print axioms JsProof.JSCert.Source.Bits.int_strict_word
#print axioms JsProof.JSCert.Source.Bits.int_same_word
#print axioms JsProof.JSCert.Source.Bits.int_payloads
#print axioms JsProof.JSCert.Source.Bits.int_different_payloads
