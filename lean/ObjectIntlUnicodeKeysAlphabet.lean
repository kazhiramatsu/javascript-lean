import ObjectStringExotic
import ObjectIntlLanguage
import ObjectIntlOptions

/-!
Two ASCII alphabets for the generated Unicode extension keys.
The first position is a lower-case letter or digit. The second is a
lower-case letter. Reads use String exotic indexed property descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.UnicodeKeys
open Values (Text)
open Objects.StringIndex (property data)
open Assign (indexKey)

def range (base : Nat) : Nat → Text
  | 0 => []
  | n+1 => base :: range (base+1) n

def alphabet := range 97 26
def digits := range 48 10
def roster := alphabet ++ digits

theorem spelling :
    alphabet = Options.ascii "abcdefghijklmnopqrstuvwxyz" ∧
    digits = Options.ascii "0123456789" := ⟨rfl,rfl⟩

variable {i j a b n : Nat}

theorem range_length (base n : Nat) : (range base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => rw [range,List.length_cons,ih]

theorem range_at (base n i : Nat) (lt : i < (range base n).length) :
    (range base n)[i] = base + i := by
  induction n generalizing base i with
  | zero => cases lt
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (range (base+1) n)[i]'(Nat.lt_of_succ_lt_succ lt) = _
      rw [ih,Nat.add_right_comm]
      rfl

def first (i : Nat) := if i < 26 then 97+i else 48+(i-26)
def second (j : Nat) := 97+j
def letter (a : Nat) := 97 ≤ a ∧ a < 123
def digit (a : Nat) := 48 ≤ a ∧ a < 58
def starts (a : Nat) := letter a ∨ digit a
def position (a : Nat) := if 97 ≤ a then a-97 else 26+(a-48)

theorem first_at (lt : i < 36) :
    property roster (indexKey i) = some (data (first i)) := by
  apply (StringIndex.property_iff (by change 36 ≤ Arrays.maxLength;decide)).mpr
  have size : i < roster.length := lt
  refine ⟨i,size,rfl,congrArg data ?_⟩
  unfold roster at size ⊢
  unfold first
  split
  next lower =>
    rw [List.getElem_append_left (show i < alphabet.length from lower)]
    exact (range_at ..).symm
  next upper =>
    rw [List.getElem_append_right (show alphabet.length ≤ i from Nat.le_of_not_lt upper)]
    exact (range_at ..).symm

theorem second_at (lt : j < 26) :
    property alphabet (indexKey j) = some (data (second j)) := by
  apply (StringIndex.property_iff (by change 26 ≤ Arrays.maxLength;decide)).mpr
  exact ⟨j,lt,rfl,congrArg data (range_at ..).symm⟩

theorem second_ok (lt : j < 26) : letter (second j) ∧ second j - 97 = j :=
  ⟨⟨Nat.le_add_right _ _,Nat.add_lt_add_left lt 97⟩,Nat.add_sub_cancel_left 97 j⟩

theorem first_ok (lt : i < 36) : starts (first i) ∧ position (first i) = i := by
  by_cases early : i < 26
  · have good := second_ok early
    rw [first,ite_eq_left early]
    exact ⟨.inl good.1,(ite_eq_left good.1.1).trans good.2⟩
  · have within : i-26 < 10 := Nat.lt_of_add_lt_add_left
      (by rw [Nat.add_sub_of_le (Nat.le_of_not_lt early)]; exact lt : 26+(i-26)<26+10)
    have ok : digit (48+(i-26)) := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left within _⟩
    have lower := Nat.lt_trans ok.2 (by decide : 58 < 97)
    rw [first,ite_eq_right early]
    refine ⟨.inr ok,?_⟩
    rw [position,ite_eq_right (Nat.not_le_of_lt lower),Nat.add_sub_cancel_left,
      Nat.add_sub_of_le (Nat.le_of_not_lt early)]

theorem letter_ok (valid : letter b) : b-97 < 26 ∧ second (b-97) = b := by
  have same := Nat.add_sub_of_le valid.1
  refine ⟨Nat.lt_of_add_lt_add_left
    (by rw [same];exact valid.2 : 97 + (b-97) < 97 + 26),same⟩

theorem start_ok (valid : starts a) : position a < 36 ∧ first (position a) = a := by
  cases valid with
  | inl l =>
    have pos := letter_ok l
    rw [position,ite_eq_left l.1,first,ite_eq_left pos.1]
    exact ⟨Nat.lt_trans pos.1 (by decide),pos.2⟩
  | inr d =>
    have small := Nat.lt_trans d.2 (by decide : 58 < 97)
    have same := Nat.add_sub_of_le d.1
    have lt : a-48 < 10 := Nat.lt_of_add_lt_add_left
      (by rw [same]; exact d.2 : 48+(a-48)<48+10)
    rw [position,ite_eq_right (Nat.not_le_of_lt small),first,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,same]
    exact ⟨Nat.add_lt_add_left lt _,rfl⟩

end JsProof.Objects.Intl.UnicodeKeys
