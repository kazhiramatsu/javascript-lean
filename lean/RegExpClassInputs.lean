import RegExpClassMatch
import RegExpProperty

/-!
Every input here is a sequence of scalar values. The matching algorithm
works on code points. The stored JavaScript strings are their actual
UTF-16 encodings, including pairs for supplementary characters.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Sets
open Values
open Property (text Packed)

def scalar (n : Nat) : Bool :=
  decide (n < 0x110000 ∧ (n < 0xD800 ∨ 0xE000 ≤ n))

theorem separate {n : Nat} (ok : scalar n = true) (m : Nat) : ¬Text.SurrogatePair n m := by
  have h := (of_decide_eq_true ok).2
  intro pair
  cases h with
  | inl low => exact Nat.not_lt_of_ge pair.1 low
  | inr high => exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 0xDC00 ≤ 0xE000) high) pair.2.1

def everyPoint : Property.Atom := ⟨.empty,true⟩

theorem packed {xs : List Nat} {n : Nat} (before : scalar n = true)
    (ok : xs.all scalar = true) : Packed everyPoint n xs := by
  induction xs generalizing n with
  | nil => exact .empty
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .add (separate before x) ⟨(of_decide_eq_true ok.1).1,rfl⟩ (ih ok.1 ok.2)

inductive Decodes : Text → List Nat → Prop where
  | empty : Decodes [] []
  | more : Text.codePointAt (Text.encode n ++ tail) 0 = some n →
      Decodes tail ns → Decodes (Text.encode n ++ tail) (n :: ns)

theorem decoding {xs : List Nat} (ok : xs.all scalar = true) : Decodes (text xs) xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .more ((packed ok.1 ok.2).point (of_decide_eq_true ok.1).1) (ih ok.2)

def tested (p : Pattern) (want : Bool) (xs : List Nat) :=
  xs.all scalar && decide (xs.length ≤ 0x110000) && (test p xs == want)

structure Tested (p : Pattern) (want : Bool) (xs : List Nat) : Prop where
  valid : Text.Representable (text xs)
  input : Decodes (text xs) xs
  outcome : Matches p xs ↔ want = true

theorem tested_ok {p : Pattern} {want : Bool} {xs : List Nat}
    (ok : tested p want xs = true) : Tested p want xs := by
  unfold tested at ok
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨values,limit⟩,result⟩ := ok
  refine ⟨(packed (n:=0) rfl values).capacity (of_decide_eq_true limit),decoding values,?_⟩
  have same : test p xs = want := by
    cases h : test p xs <;> rw [h] at result <;> cases want <;> first | rfl | cases result
  rw [← same]
  exact (test_iff p xs).symm

theorem joined (parts : List (List Nat)) :
    text parts.flatten = (parts.map text).flatten := by
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,List.map_cons,List.flatten_cons,Property.text_append,ih]

/-- The helper first tests the empty-separator join. Prove the individual
    outcomes too, regardless of whether the fallback loop executes. -/
def checks (p : Pattern) (want : Bool) (parts : List (List Nat)) :=
  tested p (want && !parts.isEmpty) parts.flatten && parts.all (tested p want)

structure Checks (p : Pattern) (want : Bool) (parts : List (List Nat)) : Prop where
  join : text parts.flatten = (parts.map text).flatten
  combined : Tested p (want && !parts.isEmpty) parts.flatten
  each : ∀ part ∈ parts, Tested p want part

theorem each_tested {p : Pattern} {want : Bool} {parts : List (List Nat)}
    (ok : parts.all (tested p want) = true) {part} (present : part ∈ parts) : Tested p want part := by
  induction parts with
  | nil => cases present
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases present with
    | head => exact tested_ok ok.1
    | tail _ mem => exact ih ok.2 mem

theorem checks_sound {p : Pattern} {want : Bool} {parts : List (List Nat)}
    (ok : checks p want parts = true) : Checks p want parts := by
  unfold checks at ok
  rw [Bool.and_eq_true] at ok
  refine ⟨joined _,tested_ok ok.1,?_⟩
  intro part present
  exact each_tested ok.2 present

end JsProof.RegExp.Sets
