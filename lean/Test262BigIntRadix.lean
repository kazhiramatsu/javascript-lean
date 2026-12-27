import TextValue

/-! ECMA-262 (2025) §6.1.6.2.21. Generate the positional numeral
from the exact magnitude. A logarithmic recursion budget suffices
for every valid radix and arbitrary integer. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntRadix
open Values

def Valid (r : Nat) := 2 ≤ r ∧ r ≤ 36

def unit (d : Nat) := if d < 10 then 48 + d else 87 + d

def decode (u : Nat) := if u < 58 then u - 48 else u - 87

theorem unit_decode (d : Nat) : decode (unit d) = d := by
  rw [unit]
  split
  next small =>
    have lt : 48+d < 58 := Nat.add_lt_add_left small 48
    rw [decode,ite_eq_left lt,Nat.add_sub_cancel_left]
  next =>
    have high : 58 ≤ 87+d := Nat.le_trans (by decide) (Nat.le_add_right 87 d)
    rw [decode,ite_eq_right (Nat.not_lt.mpr high),Nat.add_sub_cancel_left]

theorem alphabet (valid : Valid r) (lt : d < r) :
    (d < 10 ∧ unit d = 48+d ∧ unit d < 58) ∨
    (10 ≤ d ∧ unit d = 87+d ∧ 97 ≤ unit d ∧ unit d ≤ 122) := by
  rw [unit]
  by_cases small : d < 10
  · rw [ite_eq_left small]; exact .inl ⟨small,rfl,Nat.add_lt_add_left small 48⟩
  · rw [ite_eq_right small]
    have lower := Nat.le_of_not_lt small
    have upper : d ≤ 35 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt valid.2)
    exact .inr ⟨lower,rfl,Nat.add_le_add_left lower 87,Nat.add_le_add_left upper 87⟩

inductive Digits (r : Nat) : Nat → Text → Prop where
  | first : n < r → Digits r n [unit n]
  | more : r ≤ n → Digits r (n/r) xs → Digits r n (xs ++ [unit (n%r)])

def digits (r : Nat) : Nat → Nat → Text
  | 0,n => [unit n]
  | k+1,n => if n < r then [unit n] else digits r k (n/r) ++ [unit (n%r)]

def magnitude (r n : Nat) := digits r n.log2 n

theorem enough (valid : Valid r) (size : n < r^(k+1)) : Digits r n (digits r k n) := by
  induction k generalizing n with
  | zero => rw [Nat.pow_one] at size; exact .first size
  | succ k ih =>
    rw [digits]
    split
    next small => exact .first small
    next large =>
      have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) valid.1
      rw [Nat.pow_succ] at size
      exact .more (Nat.le_of_not_lt large) (ih ((Nat.div_lt_iff_lt_mul pos).mpr size))

theorem complete (valid : Valid r) (n : Nat) : Digits r n (magnitude r n) :=
  enough valid (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left valid.1 _))

theorem Digits.unique (left : Digits r n xs) (right : Digits r n ys) : xs = ys := by
  induction left generalizing ys with
  | first small =>
    cases right with
    | first => rfl
    | more large => exact False.elim (Nat.not_lt.mpr large small)
  | more large _ ih =>
    cases right with
    | first small => exact False.elim (Nat.not_lt.mpr large small)
    | more _ prev => rw [ih prev]

theorem Digits.allowed (spelling : Digits r n xs) (valid : Valid r) :
    ∀ u ∈ xs, ∃ d, d < r ∧ u = unit d := by
  induction spelling with
  | first small =>
    intro u h
    have := List.mem_singleton.mp h
    exact ⟨_,small,this⟩
  | @more n _ _ _ ih =>
    intro u h
    rcases List.mem_append.mp h with prior | last
    · exact ih u prior
    · have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) valid.1
      exact ⟨_,Nat.mod_lt n pos,List.mem_singleton.mp last⟩

def absorb (r : Nat) : Nat → Text → Nat
  | n,[] => n
  | n,u :: us => absorb r (n*r + decode u) us

theorem append_unit (r n : Nat) (xs : Text) (d : Nat) :
    absorb r n (xs ++ [unit d]) = absorb r n xs * r + d := by
  induction xs generalizing n with
  | nil => rw [List.nil_append,absorb,absorb,absorb,unit_decode]
  | cons _ _ ih => rw [List.cons_append,absorb,absorb,ih]

def read (r : Nat) (xs : Text) : Nat := absorb r 0 xs

theorem Digits.value (spelling : Digits r n xs) : read r xs = n := by
  induction spelling with
  | first =>
    rw [read,absorb,absorb,unit_decode,Nat.zero_mul,Nat.zero_add]
  | more _ _ ih =>
    rw [read] at ih
    rw [read,append_unit,ih,Nat.div_add_mod']

theorem Digits.no_leading_zero (spelling : Digits r n xs) (valid : Valid r) (positive : 0 < n) :
    ∃ u us, xs = u :: us ∧ u ≠ 48 := by
  induction spelling with
  | first =>
    refine ⟨_,_,rfl,?_⟩
    intro leading
    have eq := congrArg decode leading
    rw [unit_decode] at eq
    exact Nat.ne_of_gt positive eq
  | more size _ ih =>
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) valid.1
    obtain ⟨u,us,same,nonzero⟩ := ih (Nat.div_pos size pos)
    rw [same]
    exact ⟨u,_,rfl,nonzero⟩

def render (r : Nat) (x : Int) : Text :=
  let text := magnitude r x.natAbs
  if x < 0 then 45 :: text else text

def Spells (r : Nat) (x : Int) (text : Text) :=
  Valid r ∧ ∃ units, Digits r x.natAbs units ∧ text = if x < 0 then 45 :: units else units

theorem render_iff (valid : Valid r) : render r x = text ↔ Spells r x text := by
  constructor
  · intro eq;cases eq;exact ⟨valid,_,complete valid _,rfl⟩
  · rintro ⟨_,xs,done,rfl⟩
    rw [done.unique (complete valid _)]
    rfl

theorem roundtrip (valid : Valid r) (n : Nat) : read r (magnitude r n) = n :=
  (complete valid n).value

end JsProof.Test262.BigIntRadix
