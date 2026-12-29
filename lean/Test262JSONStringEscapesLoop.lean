import Test262JSONEscapeText
import ObjectStringSplitStream

/-! The split fields include empty strings. The array length fits a
Number, so .length - 1 is an exact natural subtraction for a nonempty
string separator at the default limit. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringEscapes
open Values (Text)
open JSONEscapeDictionary (Entries)
open Objects.Strings

def size (out sep : Text) :=
  Splitting.Stream.length out sep (Splitting.limit none)

def counted (out : Text) (want : Nat) (p : Text × Text) : Bool :=
  !p.2.isEmpty && decide (size out p.2 = want + 1)

def Counted (out : Text) (want : Nat) (p : Text × Text) :=
  p.2 ≠ [] ∧ ∃ fields, Splitting.Split out (some p.2) (Splitting.limit none) fields ∧
    fields.length = want + 1 ∧ fields.length ≤ 4294967295 ∧ fields.length - 1 = want

theorem measured {out want p} (ok : counted out want p = true) : Counted out want p := by
  rw [counted,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hasText : p.2 ≠ [] := by
    intro empty
    have bad := ok.1
    rw [empty] at bad
    cases bad
  have exactSize := Splitting.Stream.length_eq out p.2 hasText (Splitting.limit none)
  refine ⟨hasText,_,Splitting.selected out (some p.2) (Splitting.limit none),?_,?_,?_⟩
  · exact exactSize.trans ok.2
  · rw [exactSize]
    exact Nat.min_le_left ..
  · rw [exactSize,show Splitting.Stream.length out p.2 (Splitting.limit none) = want + 1 from ok.2]
    rfl

def loop (out : Text) (want : Nat) (xs : Entries) := xs.all (counted out want)

theorem splitLoop {out want} (n : Nat) (xs : Entries)
    (left : loop out want (xs.take n) = true)
    (right : loop out want (xs.drop n) = true) : loop out want xs = true := by
  induction n generalizing xs with
  | zero => exact right
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.take_succ_cons,loop,List.all_cons,Bool.and_eq_true] at left
      rw [loop,List.all_cons,Bool.and_eq_true]
      exact ⟨left.1,ih xs left.2 right⟩

def check (p : Program) : Bool :=
  (produce p (expected p)).isSome && loop (expected p) p.count p.entries

def Verified (p : Program) : Prop :=
  ∃ out, Produced p out ∧ (∀ entry ∈ p.entries, Counted out p.count entry) ∧ out = expected p

theorem checked {p out} (finalText : expected p = out)
    (actual : (produce p out).isSome = true)
    (counts : loop out p.count p.entries = true) : check p = true := by
  rw [check,finalText,actual,counts]
  rfl

theorem verified {p} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true] at ok
  exact ⟨_,produced ok.1,fun e mem => measured ((Values.checked_all ..).mp ok.2 e mem),rfl⟩

end JsProof.Test262.JSONStringEscapes
