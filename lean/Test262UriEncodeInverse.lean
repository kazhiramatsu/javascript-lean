import Test262UriEncodeOctets

/-!
No appeal to a runtime UTF-8 library. Consuming the emitted bytes with the independent decoding relation gives back the original code units, even when an arbitrary suffix follows the last percent escape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriEncode
open JsProof.Values
open UriCodec (Mode escape preserve octet_escape Pull Decodes prepend)

theorem two_range (hi : cp < 2048) : 192 ≤ 192+cp/64 ∧ 192+cp/64 < 224 := by
  have h : cp/64 < 32 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr hi
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left h 192⟩

theorem three_range (hi : cp < 65536) : 224 ≤ 224+cp/64/64 ∧ 224+cp/64/64 < 240 := by
  have h : cp/64 < 1024 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr hi
  have t : cp/64/64 < 16 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr h
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left t 224⟩

theorem four_range (hi : cp < 0x110000) :
    240 ≤ 240+cp/64/64/64 ∧ 240+cp/64/64/64 < 245 := by
  have h : cp/64 < 17408 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr hi
  have t : cp/64/64 < 272 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr h
  have u : cp/64/64/64 < 5 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr
    (Nat.lt_trans t (by decide : 272 < 5*64))
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left u 240⟩

theorem Spelled.inverse (ok : Spelled cp s) (escaped : plain m cp = false)
    (rest : Decodes m t r) : Decodes m (s ++ t) (prepend (Text.encode cp) r) := by
  have valid := ok.valid
  cases ok with
  | ascii small =>
    have hit := octet_escape (Nat.lt_trans small (by decide))
    have front := Decodes.escape (UriCodec.Escapes.ascii hit small) rest
    rw [UriCodec.single,escaped_not_preserved small escaped] at front
    rw [Text.encode,ite_eq_left (Nat.lt_trans small (by decide))]
    exact front
  | twoOctets lo hi =>
    have h := two_range hi
    have hit := octet_escape (Nat.lt_trans h.2 (by decide))
    refine .escape (.unicode hit (Nat.le_trans (by decide) h.1)
      (.two h.1 h.2) ?_ ⟨lo,valid⟩) rest
    change Pull 1 (192+cp/64-192) (trail cp ++ t) cp t
    rw [Nat.add_sub_cancel_left]
    exact more .done
  | threeOctets lo hi _ =>
    have h := three_range hi
    have hit := octet_escape (Nat.lt_trans h.2 (by decide))
    refine .escape (.unicode hit (Nat.le_trans (by decide) h.1)
      (.three h.1 h.2) ?_ ⟨lo,valid⟩) rest
    change Pull 2 (224+cp/64/64-224) (trail (cp/64) ++ (trail cp ++ t)) cp t
    rw [Nat.add_sub_cancel_left]
    exact more (more .done)
  | fourOctets lo hi =>
    have h := four_range hi
    have hit := octet_escape (Nat.lt_trans h.2 (by decide))
    refine .escape (.unicode hit (Nat.le_trans (by decide) h.1)
      (.four h.1 (Nat.lt_trans h.2 (by decide))) ?_ ⟨lo,valid⟩) rest
    change Pull 3 (240+cp/64/64/64-240)
      (trail (cp/64/64) ++ (trail (cp/64) ++ (trail cp ++ t))) cp t
    rw [Nat.add_sub_cancel_left]
    exact more (more (more .done))

theorem pair_units (pair : Text.SurrogatePair u v) :
    Text.encode (Text.pairPoint u v) = [u,v] := by
  have lo := (Text.pairPoint_range pair).1
  have small : v-0xDC00 < 0x400 := Nat.sub_lt_left_of_lt_add pair.2.2.1 pair.2.2.2
  rw [Text.encode,ite_eq_right (Nat.not_lt_of_ge lo),Text.pairPoint,Nat.add_sub_cancel,
    Nat.mul_comm (u-0xD800),Nat.add_comm (0x400*(u-0xD800)),
    Nat.add_mul_div_left _ _ (by decide : 0 < 0x400),Nat.div_eq_of_lt small,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,Nat.sub_add_cancel pair.1,
    Nat.sub_add_cancel pair.2.2.1]

theorem pair_valid (pair : Text.SurrogatePair u v) :
    scalar (Text.pairPoint u v) ∧ ∀ m, plain m (Text.pairPoint u v) = false := by
  have h := Text.pairPoint_range pair
  refine ⟨⟨h.2,.inr (Nat.le_trans (by decide) h.1)⟩,fun m => ?_⟩
  rw [plain,decide_eq_false (Nat.not_lt_of_ge (Nat.le_trans (by decide : 128 ≤ 65536) h.1))]
  rfl

end JsProof.Test262.UriEncode
