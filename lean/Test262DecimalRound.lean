import Test262DecimalGrid

/- ECMA-262 §6.1.6.1. A finite interval needs only two neighbors.
   Their comparison below is proved optimal against every binary64
   magnitude, including the extra endpoint used to test overflow. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Decimal
open Values Values.Binary64

-- For the target t/d in subnormal units the absolute error at rank m
-- is error t d m divided by d. All denominators in a comparison agree.
def error (t d m : Nat) := distance t (point d m)

def Prefers (t d a b : Nat) : Prop :=
  a = b ∨ error t d a < error t d b ∨
    (error t d a = error t d b ∧ significandAt a % 2 = 0 ∧ significandAt b % 2 = 1)

def Nearest (t d a : Nat) : Prop :=
  a ≤ infinity ∧ ∀ b, b ≤ infinity → Prefers t d a b

variable {t d i j a b : Nat}

theorem Prefers.le (h : Prefers t d a b) : error t d a ≤ error t d b := by
  rcases h with rfl | lt | ⟨eq,_⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt lt
  · exact Nat.le_of_eq eq

theorem Nearest.unique (left : Nearest t d a) (right : Nearest t d b) : a = b := by
  have x := left.2 b right.1
  have y := right.2 a left.1
  have less := x.le
  have more := y.le
  rcases x with eq | lt | ⟨_,even,_⟩
  · exact eq
  · exact False.elim (Nat.not_lt_of_le more lt)
  rcases y with eq | lt | ⟨_,_,odd⟩
  · exact eq.symm
  · exact False.elim (Nat.not_lt_of_le less lt)
  · rw [even] at odd; cases odd

private theorem on_left (h : point d i ≤ t) : error t d i = t - point d i := by
  rw [error,distance,Nat.sub_eq_zero_of_le h,Nat.add_zero]

private theorem on_right (h : t ≤ point d i) : error t d i = point d i - t := by
  rw [error,distance,Nat.sub_eq_zero_of_le h,Nat.zero_add]

private theorem left_better (positive : 0 < d)
    (lo : point d i ≤ t) (h : a < i) : error t d i < error t d a := by
  have strict := point_lt positive h
  have below := Nat.lt_of_lt_of_le strict lo
  rw [on_left lo,on_left (Nat.le_of_lt below)]
  exact Nat.sub_lt_sub_left below strict

private theorem right_better (positive : 0 < d)
    (hi : t ≤ point d i) (h : i < a) : error t d i < error t d a := by
  have strict := point_lt positive h
  rw [on_right hi,on_right (Nat.le_trans hi (Nat.le_of_lt strict))]
  exact Nat.sub_lt_sub_right hi strict

-- Both neighbors are adjacent ranks, hence exactly one significand
-- is even. The executable decision only inspects the low bit of the rank.
def select (t d i : Nat) : Nat :=
  let left := t - point d i
  let right := point d (i + 1) - t
  if left < right ∨ (left = right ∧ i % 2 = 0) then i else i + 1

private theorem odd_next (even : i%2 = 0) : (i+1)%2 = 1 := by rw [Nat.add_mod,even]

private theorem even_next (odd : i%2 = 1) : (i+1)%2 = 0 := by rw [Nat.add_mod,odd]

theorem select_neighbors (lo : point d i ≤ t) (hi : t < point d (i+1)) :
    (select t d i = i ∨ select t d i = i+1) ∧
    Prefers t d (select t d i) i ∧ Prefers t d (select t d i) (i+1) := by
  rw [select]
  dsimp only
  rw [← on_left lo,← on_right (Nat.le_of_lt hi)]
  split
  next left =>
    refine ⟨.inl rfl,.inl rfl,.inr ?_⟩
    rcases left with lt|⟨eq,even⟩
    · exact .inl lt
    · rw [significand_parity,significand_parity]
      exact .inr ⟨eq,even,odd_next even⟩
  next right =>
    refine ⟨.inr rfl,.inr ?_,.inl rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt (fun h => right (.inl h))) with eq | lt
    · have odd := (Nat.mod_two_eq_zero_or_one i).resolve_left (fun z => right (.inr ⟨eq.symm,z⟩))
      rw [significand_parity,significand_parity]
      exact .inr ⟨eq,even_next odd,odd⟩
    · exact .inl lt

theorem select_nearest (positive : 0 < d) (small : i < infinity)
    (lo : point d i ≤ t) (hi : t < point d (i+1)) : Nearest t d (select t d i) := by
  obtain ⟨which,left,right⟩ := select_neighbors lo hi
  constructor
  · rcases which with eq|eq
    · rw [eq]; exact Nat.le_of_lt small
    · rw [eq]; exact small
  · intro j _
    rcases Nat.lt_trichotomy j i with less | eq | greater
    · exact .inr (.inl (Nat.lt_of_le_of_lt left.le (left_better positive lo less)))
    · cases eq; exact left
    rcases Nat.eq_or_lt_of_le greater with eq | gt
    · cases eq; exact right
    · exact .inr (.inl (Nat.lt_of_le_of_lt right.le
        (right_better positive (Nat.le_of_lt hi) gt)))

def rank (t d : Nat) : Nat :=
  if point d infinity ≤ t then infinity else select t d (lower (t / d))

theorem rank_nearest (t : Nat) (positive : 0 < d) : Nearest t d (rank t d) := by
  rw [rank]
  split
  next bound =>
    refine ⟨Nat.le_refl _,?_⟩
    intro j le
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · exact .inl eq.symm
    · exact .inr (.inl (left_better positive bound lt))
  next small =>
    obtain ⟨lo,hi⟩ := bracket t positive
    have lt : lower (t/d) < infinity :=
      Nat.lt_of_not_ge (fun high => small (Nat.le_trans (point_le positive high) lo))
    exact select_nearest positive lt lo hi

theorem nearest_iff (t : Nat) (positive : 0 < d) (m : Nat) :
    Nearest t d m ↔ rank t d = m :=
  ⟨fun ok => (rank_nearest t positive).unique ok,
    fun eq => eq ▸ rank_nearest t positive⟩

end JsProof.Test262.Decimal
