import ObjectStringCaseTable

/-! Unicode 17 §3.12. The indexed Hangul syllables have no individual
UnicodeData decompositions. Compute the full sequence directly. The
composition pass first combines L,V, then extends LV by T if present. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Normalization
open Casing (Points)

def syllable (l v t : Nat) := 0xac00 + (l * 21 + v) * 28 + t

def hangul (n : Nat) : Option Points :=
  if 0xac00 ≤ n ∧ n < 0xd7a4 then
    let s := n - 0xac00
    let lv := s / 28
    let t := s % 28
    some ([0x1100 + lv / 21,0x1161 + lv % 21] ++ if t = 0 then [] else [0x11a7 + t])
  else none

def combine (a b : Nat) : Option Nat :=
  if 0x1100 ≤ a ∧ a < 0x1113 ∧ 0x1161 ≤ b ∧ b < 0x1176 then
    some (syllable (a - 0x1100) (b - 0x1161) 0)
  else if 0xac00 ≤ a ∧ a < 0xd7a4 ∧ (a - 0xac00) % 28 = 0 ∧ 0x11a7 < b ∧ b ≤ 0x11c2 then
    some (a + (b - 0x11a7))
  else none

variable {l v t : Nat}

theorem index_bound {a n b m : Nat} (ha : a < n) (hb : b < m) :
    a * m + b < n * m := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_right m ha)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left hb _

theorem syllable_range (hl : l < 19) (hv : v < 21) (ht : t < 28) :
    0xac00 ≤ syllable l v t ∧ syllable l v t < 0xd7a4 := by
  rw [syllable,Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (index_bound (index_bound hl hv) ht) _⟩

theorem index_parts (i : Nat) {j m : Nat} (hj : j < m) :
    (i * m + j) / m = i ∧ (i * m + j) % m = j := by
  constructor
  · exact Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (index_bound (Nat.lt_succ_self _) hj)
  · rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]

theorem hangul_parts (hl : l < 19) (hv : v < 21) (ht : t < 28) :
    hangul (syllable l v t) =
      some ([0x1100+l,0x1161+v] ++ if t = 0 then [] else [0x11a7+t]) := by
  rw [hangul,ite_eq_left (syllable_range hl hv ht)]
  dsimp only
  rw [syllable,Nat.add_assoc,Nat.add_sub_cancel_left,(index_parts _ ht).1,
    (index_parts _ ht).2,(index_parts _ hv).1,(index_parts _ hv).2]

theorem join_lv (hl : l < 19) (hv : v < 21) :
    combine (0x1100+l) (0x1161+v) = some (syllable l v 0) := by
  rw [combine,ite_eq_left ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hl _,
    Nat.le_add_right _ _,Nat.add_lt_add_left hv _⟩,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem join_lvt (hl : l < 19) (hv : v < 21) (pos : 0 < t) (ht : t < 28) :
    combine (syllable l v 0) (0x11a7+t) = some (syllable l v t) := by
  have span := syllable_range hl hv (show 0 < 28 by decide)
  rw [combine,ite_eq_right (fun h => Nat.not_lt_of_ge
    (Nat.le_trans (by decide : 0x1113 ≤ 0xac00) span.1) h.2.1)]
  have none : (syllable l v 0 - 0xac00) % 28 = 0 := by
    rw [syllable,Nat.add_zero,Nat.add_sub_cancel_left,Nat.mul_mod_left]
  rw [ite_eq_left ⟨span.1,span.2,none,Nat.lt_add_of_pos_right pos,
    Nat.add_le_add_left (Nat.le_of_lt_succ ht) _⟩,
    Nat.add_sub_cancel_left,syllable,Nat.add_zero,syllable]

theorem combined_bound (ok : combine a b = some c) : c < 0x110000 := by
  unfold combine at ok
  split at ok
  next h =>
    rw [← Option.some.inj ok]
    have hl := Nat.sub_lt_right_of_lt_add (m:=19) h.1 h.2.1
    have hv := Nat.sub_lt_right_of_lt_add (m:=21) h.2.2.1 h.2.2.2
    exact Nat.lt_trans (syllable_range hl hv (by decide)).2 (by decide)
  next =>
    split at ok
    next h =>
      rw [← Option.some.inj ok]
      have bound := Nat.le_trans (Nat.sub_le b 0x11a7) h.2.2.2.2
      exact Nat.lt_trans (Nat.add_lt_add_of_lt_of_le h.2.1 bound) (by decide)
    next => cases ok

theorem syllable_covered (lo : 0xac00 ≤ n) (hi : n < 0xd7a4) :
    ∃ l v t, l < 19 ∧ v < 21 ∧ t < 28 ∧ n = syllable l v t := by
  let s := n - 0xac00
  have bound : s < 19 * 21 * 28 :=
    Nat.sub_lt_right_of_lt_add (m:=19*21*28) lo hi
  refine ⟨s / 28 / 21,s / 28 % 21,s % 28,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 21)).mpr
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 28)).mpr bound),
    Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),?_⟩
  rw [syllable,Nat.div_add_mod',Nat.add_assoc,Nat.div_add_mod',Nat.add_sub_of_le lo]

theorem hangul_bound (ok : hangul n = some xs) : Casing.Bounded xs := by
  by_cases h : 0xac00 ≤ n ∧ n < 0xd7a4
  · obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := syllable_covered h.1 h.2
    rw [hangul_parts ha hb hc] at ok
    rw [← Option.some.inj ok,List.cons_append,List.cons_append,List.nil_append,
      Casing.bounded_cons,Casing.bounded_cons]
    refine ⟨Nat.lt_trans (Nat.add_lt_add_left ha _) (by decide),
      Nat.lt_trans (Nat.add_lt_add_left hb _) (by decide),?_⟩
    split
    next => intro x mem;cases mem
    next => exact Casing.bounded_single (Nat.lt_trans (Nat.add_lt_add_left hc _) (by decide))
  · rw [hangul,ite_eq_right h] at ok
    cases ok

end JsProof.Objects.Strings.Normalization
