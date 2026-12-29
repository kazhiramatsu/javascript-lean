import Init

/-! Index arithmetic for ECMA-262 (2025) §23.2.3.25. The remaining reverse
window excludes both endpoints after a swap. The proof works for zero,
odd and even lengths, and arbitrary values in any larger aliased view. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Mirror

def upper (n i : Nat) := n - (i+1)

theorem advancing {i n : Nat} : i < upper n i ↔ i < n / 2 := by
  rw [upper,Nat.lt_sub_iff_add_lt]
  have eq : i+1 ≤ n/2 ↔ (i+1)*2 ≤ n := Nat.le_div_iff_mul_le (by decide)
  rw [Nat.mul_two,Nat.succ_add] at eq
  exact eq.symm

theorem inside {i n : Nat} (hi : i < n) : upper n i < n :=
  Nat.sub_lt (Nat.zero_lt_of_lt hi) (Nat.succ_pos _)

theorem flip {i n : Nat} (hi : i < n) : upper n (upper n i) = i := by
  rw [upper,upper,← Nat.sub_sub,Nat.sub_sub_self hi]; rfl

theorem unequal {i j n : Nat} (x : i < n) (y : j < n) (ne : i ≠ j) :
    upper n i ≠ upper n j := by
  intro eq
  apply ne
  exact (flip x).symm.trans ((congrArg (upper n) eq).trans (flip y))

theorem lower_lt {i n : Nat} (lo : i < n/2) : i < n :=
  Nat.lt_of_lt_of_le (advancing.mpr lo) (Nat.sub_le _ _)

variable {α : Type}

def exchange (a : Nat → α) (lo hi j : Nat) :=
  if j = lo then a hi else if j = hi then a lo else a j

def window (a : Nat → α) (n lo j : Nat) :=
  if j < n ∧ lo ≤ j ∧ lo ≤ upper n j then a (upper n j) else a j

theorem done (a : Nat → α) (n j : Nat) : window a n (n/2) j = a j := by
  unfold window
  split
  · rename_i use
    obtain ⟨valid,left,right⟩ := use
    have lo : j ≤ upper n j := Nat.le_of_not_lt fun h =>
      Nat.not_lt_of_le right (advancing.mp ((flip valid).symm ▸ h))
    have hi : upper n j ≤ j := Nat.le_of_not_lt fun h => Nat.not_lt_of_le left (advancing.mp h)
    rw [Nat.le_antisymm hi lo]
  · rfl

theorem remove (a : Nat → α) {n lo : Nat} (step : lo < n/2) (j : Nat) :
    window (exchange a lo (upper n lo)) n (lo+1) j = window a n lo j := by
  have active := advancing.mpr step
  have valid := lower_lt step
  by_cases l : j = lo
  · subst j
    rw [window,ite_eq_right (fun h => Nat.not_succ_le_self _ h.2.1),exchange,ite_eq_left rfl,
        window,ite_eq_left ⟨valid,Nat.le_refl _,Nat.le_of_lt active⟩]
  by_cases h : j = upper n lo
  · subst j
    rw [window,flip valid,ite_eq_right (fun h => Nat.not_succ_le_self _ h.2.2),exchange,
        ite_eq_right (Nat.ne_of_gt active),ite_eq_left rfl,window,flip valid,
        ite_eq_left ⟨inside valid,Nat.le_of_lt active,Nat.le_refl _⟩]
  by_cases member : j < n ∧ lo ≤ j ∧ lo ≤ upper n j
  · obtain ⟨bound,left,right⟩ := member
    have other : upper n j ≠ lo := fun eq => h ((flip bound).symm.trans (congrArg (upper n) eq))
    have ml : lo < j := Nat.lt_of_le_of_ne left (Ne.symm l)
    have mr : lo < upper n j := Nat.lt_of_le_of_ne right (Ne.symm other)
    rw [window,ite_eq_left ⟨bound,ml,mr⟩,exchange,ite_eq_right other,
      ite_eq_right (unequal bound valid l),window,ite_eq_left ⟨bound,left,right⟩]
  · have outside : ¬(j < n ∧ lo+1 ≤ j ∧ lo+1 ≤ upper n j) :=
      fun part => member ⟨part.1,Nat.le_of_lt part.2.1,Nat.le_of_lt part.2.2⟩
    rw [window,ite_eq_right outside,exchange,ite_eq_right l,ite_eq_right h,
      window,ite_eq_right member]

theorem reflected (a : Nat → α) {n i : Nat} (bound : i < n) :
    window a n 0 i = a (upper n i) :=
  ite_eq_left ⟨bound,Nat.zero_le _,Nat.zero_le _⟩

theorem preserved (a : Nat → α) {n i : Nat} (outside : n ≤ i) :
    window a n 0 i = a i :=
  ite_eq_right fun h => Nat.not_lt_of_le outside h.1

theorem involution (a : Nat → α) (n i : Nat) :
    window (window a n 0) n 0 i = a i := by
  by_cases h : i < n
  · rw [reflected _ h,reflected _ (inside h),flip h]
  · rw [preserved _ (Nat.le_of_not_lt h),preserved _ (Nat.le_of_not_lt h)]

end JsProof.Objects.TypedArrays.Mirror
