import Test262Decimal

/-! ECMA-262 (2025) §§7.1.4.1.3 and 12.9.3.3. A finite decimal
coefficient c and exponent e denote c × 10^e before a unary sign.
A decimal window drops only digits beyond the twentieth place. If
those are all zero the coefficient already has at most 20 significant
digits. Otherwise the specification permits either adjacent endpoint. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RoundMV

structure Window where
  places : Nat
  head : Nat
  deriving Repr, Lean.ToExpr

def Window.low (w : Window) := w.head * 10^w.places
def Window.high (w : Window) := (w.head + 1) * 10^w.places

def Window.Fits (w : Window) (c : Nat) : Prop :=
  w.head < 10^20 ∧ (w.places = 0 ∨ 10^19 ≤ w.head) ∧ w.low ≤ c ∧ c < w.high

instance : Decidable (Window.Fits w c) := by unfold Window.Fits; infer_instance

theorem Window.separated {w v : Window} (a : w.Fits c) (b : v.Fits c)
    (lt : w.places < v.places) : False := by
  have pos : 10^19 ≤ v.head := b.2.1.resolve_left
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  have far : w.high ≤ v.low := calc
    w.high ≤ 10^20 * 10^w.places := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.1)
    _ = 10^19 * 10^(w.places+1) := by
      rw [Nat.pow_succ 10 19,Nat.pow_succ 10 w.places,Nat.mul_comm (10^w.places),Nat.mul_assoc]
    _ ≤ 10^19 * 10^v.places :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt)
    _ ≤ v.low := Nat.mul_le_mul_right _ pos
  exact Nat.not_lt_of_le (Nat.le_trans far b.2.2.1) a.2.2.2

theorem Window.same_head {w v : Window} (a : w.Fits c) (b : v.Fits c)
    (same : w.places = v.places) : w.head ≤ v.head := by
  apply Nat.le_of_not_gt
  intro lt
  have far : v.high ≤ w.low := by
    rw [high,low,same]
    exact Nat.mul_le_mul_right _ lt
  exact Nat.not_lt_of_le (Nat.le_trans far a.2.2.1) b.2.2.2

theorem Window.unique {w v : Window} (a : w.Fits c) (b : v.Fits c) : w = v := by
  have places := Nat.le_antisymm (Nat.le_of_not_gt (Window.separated b a))
    (Nat.le_of_not_gt (Window.separated a b))
  have head := Nat.le_antisymm (Window.same_head a b places) (Window.same_head b a places.symm)
  cases w; cases v; cases places; cases head; rfl

inductive Choice (c : Nat) : Nat → Prop where
  | lower {w : Window} : w.Fits c → Choice c w.low
  | upper {w : Window} : w.Fits c → w.low ≠ c → Choice c w.high

theorem Window.choices {w : Window} (fits : w.Fits c) :
    Choice c m ↔ m = w.low ∨ (w.low ≠ c ∧ m = w.high) := by
  constructor
  · intro h
    cases h with
    | lower ok => cases Window.unique fits ok; exact .inl rfl
    | upper ok more => cases Window.unique fits ok; exact .inr ⟨more,rfl⟩
  · rintro (rfl | ⟨more,rfl⟩)
    · exact .lower fits
    · exact .upper fits more

theorem Window.trailing {w : Window} (fits : w.Fits c) (zeros : w.low = c) :
    Choice c m ↔ m = c := by
  rw [Window.choices fits,zeros]
  exact ⟨fun h => h.elim id (fun h => False.elim (h.1 rfl)),Or.inl⟩

theorem Window.short (small : c < 10^20) : Choice c m ↔ m = c := by
  have ok : Window.Fits ⟨0,c⟩ c := by
    refine ⟨small,.inl rfl,?_,?_⟩
    · simp only [low,Nat.pow_zero,Nat.mul_one,Nat.le_refl]
    · simp only [high,Nat.pow_zero,Nat.mul_one,Nat.lt_succ_self]
  exact Window.trailing ok (Nat.mul_one _)

-- The proposal is intentionally bounded. Only a checked Fits witness
-- is used in the proof. An exhausted budget cannot license a choice.
def places : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => if n < 10^20 then 0 else places k (n/10) + 1

def candidate (c : Nat) : Window :=
  let d := places 20 c
  ⟨d,c / 10^d⟩

theorem places_bound (c k : Nat) (bound : c < 10^(20+k)) :
    c / 10^(places k c) < 10^20 ∧
    (places k c = 0 ∨ 10^19 ≤ c / 10^(places k c)) := by
  induction k generalizing c with
  | zero =>
    rw [places,Nat.pow_zero,Nat.div_one]
    exact ⟨bound,.inl rfl⟩
  | succ k ih =>
    rw [places]
    split
    next small =>
      rw [Nat.pow_zero,Nat.div_one]
      exact ⟨small,.inl rfl⟩
    next large =>
      rw [Nat.add_succ,Nat.pow_succ] at bound
      have nextBound := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr bound
      obtain ⟨cap,lower⟩ := ih _ nextBound
      rw [Nat.pow_succ' (m:=10) (n:=places k (c/10)),← Nat.div_div_eq_div_mul]
      refine ⟨cap,.inr ?_⟩
      cases lower with
      | inr ok => exact ok
      | inl zero =>
        rw [zero,Nat.pow_zero,Nat.div_one]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (Nat.le_of_not_gt large)

theorem candidate_fits (bound : c < 10^40) : (candidate c).Fits c := by
  obtain ⟨cap,lower⟩ := places_bound c 20 bound
  have pos : 0 < 10^(places 20 c) := Nat.pow_pos (by decide)
  exact ⟨cap,lower,(Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _),
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

end JsProof.Test262.RoundMV
