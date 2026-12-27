import Test262NumberTextChoice

/-! The search goes from coarser grids to finer grids. A failed grid
also excludes each of its sublattices. The step-one grid always
contains the exact value. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 6000

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64 Decimal

variable {m d c p q b : Nat} {r : Pair}

def Selected (m b : Nat) (r : Pair) : Prop :=
  r.power ≤ b ∧ Best m (10^r.power) r.coefficient ∧
  (r.coefficient = exactValue m / 10^r.power ∨ r.coefficient = exactValue m / 10^r.power + 1) ∧
  (r.power < b → ∀ j, ¬Accepts m (10^(r.power+1)) j)

theorem ten_pos (p : Nat) : 0 < 10^p := Nat.pow_pos (by decide)

theorem search_step (m b : Nat) :
    search m (b+1) = pick (b+1) (fun _ => search m b) (choose m (10^(b+1))) := by
  rfl

theorem search_selected (bound : m ≤ infinity) (b : Nat) : Selected m b (search m b) := by
  induction b with
  | zero =>
    change Selected m 0 ⟨exactValue m,0⟩
    exact ⟨Nat.le_refl 0,unit_grid bound,.inl (Nat.div_one (exactValue m)).symm,
      fun lt => False.elim (Nat.lt_irrefl 0 lt)⟩
  | succ b ih =>
    rw [search_step]
    cases ok : choose m (10^(b+1)) with
    | some c =>
      change Selected m (b+1) ⟨c,b+1⟩
      have step := chosen (ten_pos (b+1)) ok
      exact ⟨Nat.le_refl _,step.1,step.2,fun lt => False.elim (Nat.lt_irrefl _ lt)⟩
    | none =>
      change Selected m (b+1) (search m b)
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,ih.2.2.1,?_⟩
      intro _
      rcases Nat.eq_or_lt_of_le ih.1 with eq|lt
      · rw [eq]
        exact (choose_none (ten_pos _)).mp ok
      · exact ih.2.2.2 lt

theorem lower_grid (le : p ≤ q) (h : Accepts m (10^q) c) :
    Accepts m (10^p) (c * 10^(q-p)) := by
  unfold Accepts
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]
  exact h

theorem Selected.no_multiple (s : Selected m b r) (h : r.power < b)
    (gt : r.power < q) (c : Nat) : ¬Accepts m (10^q) c := by
  intro result
  exact s.2.2.2 h _ (lower_grid gt result)

theorem Selected.indivisible (s : Selected m b r) (h : r.power < b) :
    ¬10 ∣ r.coefficient := by
  rintro ⟨k,hk⟩
  apply s.2.2.2 h k
  unfold Accepts
  rw [Nat.pow_succ,Nat.mul_comm (10^r.power),← Nat.mul_assoc,Nat.mul_comm k,← hk]
  exact s.2.1.1

theorem Selected.lower (s : Selected m b r) (size : atOrder (exactValue m) b) :
    10^(b-r.power) ≤ r.coefficient := by
  have le : 10^(b-r.power) ≤ exactValue m / 10^r.power := by
    apply (Nat.le_div_iff_mul_le (ten_pos _)).mpr
    rw [← Nat.pow_add,Nat.sub_add_cancel s.1]
    exact size.1
  rcases s.2.2.1 with eq|eq
  · rw [eq]; exact le
  · rw [eq]; exact Nat.le_succ_of_le le

theorem Selected.upper (s : Selected m b r) (size : atOrder (exactValue m) b) :
    r.coefficient ≤ 10^(b-r.power+1) := by
  have lt : exactValue m / 10^r.power < 10^(b-r.power+1) := by
    apply (Nat.div_lt_iff_lt_mul (ten_pos _)).mpr
    rw [← Nat.pow_add,Nat.add_right_comm,Nat.sub_add_cancel s.1]
    exact size.2
  rcases s.2.2.1 with eq|eq
  · rw [eq]; exact Nat.le_of_lt lt
  · rw [eq]; exact lt

theorem Selected.carry (s : Selected m b r)
    (eq : r.coefficient = 10^(b-r.power+1)) : r.power = b ∧ r.coefficient = 10 := by
  rcases Nat.eq_or_lt_of_le s.1 with e|lt
  · refine ⟨e,?_⟩
    rw [eq,e,Nat.sub_self]
  · apply False.elim
    apply s.indivisible lt
    rw [eq,Nat.pow_succ,Nat.mul_comm]
    exact ⟨_,rfl⟩

end JsProof.Test262.NumberText
