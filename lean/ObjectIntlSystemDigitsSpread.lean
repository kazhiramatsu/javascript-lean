import ObjectIntlSystemDigitsTable
import ObjectStringIterator
import ObjectIntlCanonicalResult

/-!
Spread follows StringIteratorPrototype.next over UTF-16. The proof is
uniform for all scalar sequences, including a mixture of BMP digits and
supplementary ones. No split at a code-unit boundary is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemDigits
open Values (Text)
open Strings.Iteration (Drains)
open Locales (text)

theorem shifts (first : Nat)
    (small : first+9 < 0x110000) (apart : first+9 < 0xD800 ∨ 0xDFFF < first) :
    ∀ i ∈ indices, scalar (first+i) = true := by
  intro i mem
  have bound := of_decide_eq_true ((Values.checked_all (fun n => decide (n ≤ 9)) indices).mp rfl i mem)
  have le := Nat.add_le_add_left bound first
  refine decide_eq_true ⟨Nat.lt_of_le_of_lt le small,?_⟩
  exact apart.elim (fun lt => .inl (Nat.lt_of_le_of_lt le lt))
    (fun gt => .inr (Nat.lt_of_lt_of_le gt (Nat.le_add_right first i)))

theorem scalars {a : Alphabet} (good : a.check = true) :
    a.codepoints.all scalar = true := by
  cases a with
  | han => exact good
  | linear n =>
    rw [Alphabet.check,decide_eq_true_eq] at good
    rw [Alphabet.codepoints,List.all_map]
    exact (Values.checked_all _ _).mpr (shifts n good.1 good.2)

theorem spread (xs : List Nat) (ok : xs.all scalar = true) :
    Drains (.ready (xs.map Text.encode).flatten) (xs.map Text.encode) := by
  induction xs with
  | nil => exact .empty .empty
  | cons x xs ih =>
    rw [List.all_cons,scalar,Bool.and_eq_true,decide_eq_true_eq] at ok
    have tail := ih ok.2
    rw [List.map_cons,List.flatten_cons,Text.encode]
    split
    · refine .step (.single ?_) tail
      intro v ys _ pair
      exact ok.1.2.elim (fun lt => (Nat.not_lt_of_ge pair.1) lt)
        (fun gt => (Nat.not_lt_of_ge (Nat.le_trans (by decide : 0xDC00 ≤ 0xDFFF) (Nat.le_of_lt gt))) pair.2.1)
    next ge => exact .step (.pair (Text.encoded_pair (Nat.le_of_not_lt ge) ok.1.1)) tail

theorem units (a : Alphabet) : a.values.length = 10 := by
  rw [Alphabet.values,Alphabet.codepoints,List.length_map,List.length_map]
  rfl

def digit (a : Alphabet) (n : Nat) := Text.encode (a.symbol n)

theorem slot (a : Alphabet) (i : Nat) (mem : i ∈ indices) :
    Arrays.slot ((a.values.map text).map some) i = some (text (digit a i)) := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def nth : List Text → Nat → Option Text
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => nth xs i

def expected (a : Alphabet) (i : Nat) := nth (Strings.Iteration.split a.source) i

theorem separated {a : Alphabet} (ok : a.check = true) :
    Strings.Iteration.split a.source = a.values := by
  have unique {c xs ys} (p : Drains c xs) (q : Drains c ys) : xs = ys := by
    induction p generalizing ys with
    | empty step =>
      cases q with
      | empty => rfl
      | step first _ => cases step.unique first
    | step first _ ih =>
      cases q with
      | empty step => cases first.unique step
      | step second more => cases first.unique second; exact congrArg (List.cons _) (ih more)
  exact unique (Strings.Iteration.drains _) (spread _ (scalars ok))

theorem same {a : Alphabet} (ok : a.check = true) {i : Nat} (mem : i ∈ indices) :
    expected a i = some (digit a i) := by
  rw [expected,separated ok]
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end JsProof.Objects.Intl.SystemDigits
