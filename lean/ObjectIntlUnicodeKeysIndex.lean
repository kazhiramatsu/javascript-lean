import ObjectIntlUnicodeKeysAlphabet

/-!
The nested loop has an explicit inverse. No permutation, uniqueness
or exhaustive sampling assumption is made for the 936 generated keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.UnicodeKeys
open Values (Text)
open Assign (indexKey)
open StringIndex (property data)

def index (n : Nat) := (n / 26,n % 26)
def ordinal (i j : Nat) := j + 26 * i
def key (n : Nat) : Text := [first (index n).1,second (index n).2]
def ukey (a b : Nat) := Language.alphaNum a = true ∧ Language.letter b = true

variable {i j n m a b : Nat}

theorem language : ukey a b ↔ starts a ∧ letter b := by
  rw [ukey,Language.alphaNum,Bool.or_eq_true,Language.letter,Language.letter,Language.digit,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨h,lo,hi⟩
    constructor
    · cases h with
      | inl l => exact .inl ⟨l.1,Nat.lt_succ_of_le l.2⟩
      | inr l => exact .inr ⟨l.1,Nat.lt_succ_of_le l.2⟩
    · exact ⟨lo,Nat.lt_succ_of_le hi⟩
  · rintro ⟨h,lo,hi⟩
    constructor
    · cases h with
      | inl l => exact .inl ⟨l.1,Nat.le_of_lt_succ l.2⟩
      | inr l => exact .inr ⟨l.1,Nat.le_of_lt_succ l.2⟩
    · exact ⟨lo,Nat.le_of_lt_succ hi⟩

theorem within (lt : n < 936) : (index n).1 < 36 ∧ (index n).2 < 26 :=
  ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 26)).mpr lt,Nat.mod_lt _ (by decide)⟩

theorem legal (lt : n < 936) :
    ukey (first (index n).1) (second (index n).2) :=
  language.mpr ⟨(first_ok (within lt).1).1,(second_ok (within lt).2).1⟩

theorem sameOrdinal (n : Nat) : ordinal (index n).1 (index n).2 = n :=
  Nat.mod_add_div n 26

theorem coordinates (low : j < 26) (i : Nat) : index (ordinal i j) = (i,j) := by
  rw [index,ordinal,Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low,Nat.zero_add]

theorem limited (hi : i < 36) (low : j < 26) : ordinal i j < 936 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 26)).mp
    (show (index (ordinal i j)).1 < 36 from by rw [coordinates low]; exact hi)

private theorem both {f : Nat → Nat → α} {i j a b : Nat} (x : i = a) (y : j = b) :
    f i j = f a b := by cases x;cases y;rfl

theorem unique (l : n < 936) (r : m < 936) (same : key n = key m) : n = m := by
  obtain ⟨x,y⟩ := List.cons.inj same
  have fe := ((first_ok (within l).1).2.symm.trans (congrArg position x)).trans
    (first_ok (within r).1).2
  have se := ((second_ok (within l).2).2.symm.trans
    (congrArg (fun u => u-97) (List.cons.inj y).1)).trans (second_ok (within r).2).2
  exact (sameOrdinal n).symm.trans
    ((both (f:=ordinal) fe se).trans (sameOrdinal m))

theorem covers (good : ukey a b) :
    ∃ n, n < 936 ∧ key n = [a,b] ∧ ∀ m, m < 936 → key m = [a,b] → m = n := by
  obtain ⟨hi,lo⟩ := language.mp good
  obtain ⟨fitA,fa⟩ := start_ok hi
  obtain ⟨fitB,sb⟩ := letter_ok lo
  have small := limited fitA fitB
  have eq : key (ordinal (position a) (b-97)) = [a,b] := by
    rw [key,coordinates fitB]
    exact both (f:=fun x y => [x,y]) fa sb
  exact ⟨_,small,eq,fun _ bound found => unique bound small (found.trans eq.symm)⟩

def next (i j : Nat) := if j+1 < 26 then (i,j+1) else (i+1,0)

theorem advance (n : Nat) : next (index n).1 (index n).2 = index (n+1) := by
  have low : (index n).2 < 26 := Nat.mod_lt _ (by decide)
  have revertIndex := sameOrdinal n
  let i := (index n).1
  let j := (index n).2
  have add : n+1 = ordinal i (j+1) := by
    rw [← revertIndex]
    exact (Nat.succ_add ..).symm
  rw [next]
  split
  next inside =>
    rw [add,coordinates (show j+1 < 26 from inside)]
  next past =>
    have last : j+1 = 26 := Nat.le_antisymm low (Nat.le_of_not_lt past)
    have shift : n+1 = ordinal (i+1) 0 := by
      rw [add,last,ordinal,ordinal,Nat.zero_add,Nat.mul_succ,Nat.add_comm]
    rw [shift,coordinates (by decide : 0 < 26)]

end JsProof.Objects.Intl.UnicodeKeys
