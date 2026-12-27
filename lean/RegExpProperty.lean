import TextValue
import Test262UnicodeRanges

/-!
An anchored repetition of a single Unicode character class. In this
fragment the direction is forward, there are no captures or alternatives,
and the final continuation accepts only at the end of the input.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Property
open Values Test262.Unicode

/-- The table acts on a Unicode code point, including a lone surrogate. -/
structure Atom where
  table : Ranges
  negative : Bool

def Atom.accepts (a : Atom) (n : Nat) : Prop :=
  n < 0x110000 ∧ a.table.contains n = !a.negative

/-- CodePointAt reads the actual next symbol. Advancing by its encoding
    consumes both code units for a supplementary character. -/
inductive Consume (a : Atom) : Text → Text → Prop where
  | one (point : Text.codePointAt (Text.encode n ++ rest) 0 = some n)
      (included : a.accepts n) : Consume a (Text.encode n ++ rest) rest

inductive Repeat (a : Atom) : Text → Prop where
  | stop : Repeat a []
  | more : Consume a input rest → Repeat a rest → Repeat a input

def Matches (a : Atom) (input : Text) : Prop :=
  ∃ rest, Consume a input rest ∧ Repeat a rest

/-- UTF16Encoding of a sequence passed to String.fromCodePoint. -/
def text : List Nat → Text
  | [] => []
  | n :: ns => Text.encode n ++ text ns

/-- A high surrogate immediately followed by a low surrogate would
    change the sequence observed by the regexp engine. -/
inductive Packed (a : Atom) : Nat → List Nat → Prop where
  | empty : Packed a prev []
  | add : ¬ Text.SurrogatePair prev n → a.accepts n →
      Packed a n ns → Packed a prev (n :: ns)

variable {a : Atom} {prev n : Nat} {ns : List Nat} {input rest : Text}

theorem text_append (left right : List Nat) :
    text (left ++ right) = text left ++ text right := by
  induction left with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, text, text, ih, List.append_assoc]

theorem text_size (xs : List Nat) : (text xs).length ≤ xs.length * 2 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have one : (Text.encode x).length ≤ 2 := by
      rw [Text.encode]
      split <;> simp only [List.length_cons, List.length_nil] <;> decide
    rw [text, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ 2]
    exact Nat.add_le_add one ih

theorem Packed.valid (p : Packed a prev ns) : Text.Valid (text ns) := by
  induction p with
  | empty => intro u h; cases h
  | add _ a _ ih => exact Text.valid_append.mpr ⟨Text.encode_valid a.1, ih⟩

theorem Packed.capacity (p : Packed a prev ns) (size : ns.length ≤ 0x110000) :
    Text.Representable (text ns) :=
  ⟨p.valid, Nat.le_trans (text_size ns)
    (Nat.le_trans (Nat.mul_le_mul_right 2 size) (by decide))⟩

theorem Packed.next (p : Packed a prev ns) (first : Text.unitAt (text ns) 0 = some n) :
    ¬ Text.SurrogatePair prev n := by
  cases p with
  | empty => cases first
  | @add _ x _ separate good _ =>
    rw [text, Text.encode] at first
    split at first
    · cases first; exact separate
    · next large =>
      cases first
      intro pair
      exact Nat.not_lt_of_ge pair.2.2.1 (Text.encoded_pair (Nat.le_of_not_lt large) good.1).2.1

theorem Packed.point (p : Packed a n ns) (bound : n < 0x110000) :
    Text.codePointAt (text (n :: ns)) 0 = some n := by
  rw [text, Text.encode]
  split
  · apply Text.codePointAt_unit rfl
    intro v atOne
    apply p.next
    cases eq : text ns with
    | nil => rw [eq] at atOne; cases atOne
    | cons u us => rw [eq] at atOne; cases atOne; rfl
  · next large =>
    have lo := Nat.le_of_not_lt large
    have read := Text.codePointAt_pair
      (s := ((n - 0x10000) / 0x400 + 0xD800) ::
        ((n - 0x10000) % 0x400 + 0xDC00) :: text ns) (i := 0)
      (u := (n - 0x10000) / 0x400 + 0xD800) (v := (n - 0x10000) % 0x400 + 0xDC00)
      rfl rfl (Text.encoded_pair lo bound)
    unfold Text.pairPoint at read
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_comm, Nat.div_add_mod,
      Nat.sub_add_cancel lo] at read
    exact read

theorem Packed.repeat (p : Packed a prev ns) : Repeat a (text ns) := by
  induction p with
  | empty => exact .stop
  | add _ good tail ih => exact .more (.one (tail.point good.1) good) ih

theorem Packed.matches (p : Packed a prev ns) (somePoint : ns ≠ []) :
    Matches a (text ns) := by
  cases p with
  | empty => exact (somePoint rfl).elim
  | add _ good tail => exact ⟨_, .one (tail.point good.1) good, tail.repeat⟩

theorem Consume.advances (step : Consume a input rest) : rest.length < input.length := by
  cases step with
  | @one x tail _ _ =>
    rw [List.length_append, Text.encode]
    split <;> exact Nat.lt_add_of_pos_left (Nat.zero_lt_succ _)

theorem noEmpty : ¬ Matches a [] := by
  rintro ⟨_,first,_⟩
  exact Nat.not_lt_zero _ first.advances

end JsProof.RegExp.Property
