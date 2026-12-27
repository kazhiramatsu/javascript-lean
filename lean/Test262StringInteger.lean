import Test262NumericText

/-! ECMA-262 (2025) §7.1.14, StringIntegerLiteral. Share the exact
UTF-16 space and digit scanner with StringNumericLiteral. This grammar
admits neither decimal fractions nor exponent notation. The digits
accumulate in Nat without rounding, a digit budget or a Number cast. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntText
open Values

inductive Digits (radix : Nat) : Nat → Text → Nat → Prop where
  | endOfInput : Digits radix a [] a
  | next : NumericText.digit radix u = some d →
      Digits radix (a * radix + d) tail n → Digits radix a (u :: tail) n

def scan (radix a count : Nat) (s : Text) : Option Nat :=
  let out := NumericText.scan radix a count s
  match out.rest with
  | [] => some out.value
  | _ :: _ => none

theorem scanned : scan radix a count s = some n ↔ Digits radix a s n := by
  induction s generalizing a count with
  | nil =>
    change some a = some n ↔ _
    exact ⟨fun h => by cases h; exact .endOfInput,fun h => by cases h; rfl⟩
  | cons u us ih =>
    simp only [scan,NumericText.scan]
    cases d : NumericText.digit radix u with
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases h with
        | next got => rw [d] at got; cases got
    | some v =>
      constructor
      · intro h; exact .next d ((ih (a := a * radix + v) (count := count + 1)).mp h)
      · intro h; cases h with
        | next got rest =>
          rw [d] at got; cases got
          exact (ih (a := a * radix + v) (count := count + 1)).mpr rest

theorem digits_unique (left : Digits r a s n) (right : Digits r a s m) : n = m :=
  Option.some.inj (((scanned (count := 0)).mpr left).symm.trans
    ((scanned (count := 0)).mpr right))

theorem invalid_unit (bad : NumericText.digit r u = none) :
    ¬ Digits r a (before ++ (u :: after)) n := by
  induction before generalizing a with
  | nil =>
    intro h; cases h with
    | next got => rw [bad] at got; cases got
  | cons _ _ ih =>
    intro h; cases h with
    | next _ tail => exact ih tail

inductive Form where
  | decimal (negative : Bool)
  | binary
  | octal
  | hex

def Form.base : Form → Nat
  | .decimal _ => 10
  | .binary => 2
  | .octal => 8
  | .hex => 16

def Form.value (f : Form) (n : Nat) : Int :=
  match f with
  | .decimal true => -(n : Int)
  | _ => n

theorem no_separator {f : Form} : ¬ Digits f.base a (before ++ (95 :: after)) n := by
  apply invalid_unit
  cases f <;> rfl

-- A sign can occur only at the start of a decimal production.
def split : Text → Option (Form × Text)
  | [] => none
  | 48 :: 88 :: t | 48 :: 120 :: t => some (.hex,t)
  | 48 :: 66 :: t | 48 :: 98 :: t => some (.binary,t)
  | 48 :: 79 :: t | 48 :: 111 :: t => some (.octal,t)
  | s => some (.decimal (NumericText.sign s).1,(NumericText.sign s).2)

inductive Literal (s : Text) : Int → Prop where
  | blank : split (NumericText.trim s) = none → Literal s 0
  | digits : split (NumericText.trim s) = some (f,u :: us) →
      Digits f.base 0 (u :: us) n → Literal s (f.value n)

def parse (s : Text) : Option Int :=
  match split (NumericText.trim s) with
  | none => some 0
  | some (_,[]) => none
  | some (f,u :: us) => (scan f.base 0 0 (u :: us)).map f.value

theorem parse_iff : parse s = some z ↔ Literal s z := by
  constructor
  · intro run
    unfold parse at run
    split at run
    next empty => cases run; exact .blank empty
    next => cases run
    next f u us head =>
      cases read : scan f.base 0 0 (u :: us) with
      | none => rw [read] at run; cases run
      | some n =>
        rw [read] at run; cases run
        exact .digits head (scanned.mp read)
  · intro spec
    cases spec with
    | blank empty => rw [parse,empty]
    | digits head acc =>
      rw [parse,head]
      dsimp only
      rw [(scanned (count := 0)).mpr acc]
      rfl

theorem syntax_iff : parse s = none ↔ ∀ z, ¬ Literal s z := by
  constructor
  · intro no _ valid; rw [parse_iff.mpr valid] at no; cases no
  · intro invalid
    cases run : parse s with
    | none => rfl
    | some z => exact False.elim (invalid z (parse_iff.mp run))

theorem deterministic (left : Literal s a) (right : Literal s b) : a = b :=
  Option.some.inj ((parse_iff.mpr left).symm.trans (parse_iff.mpr right))

end JsProof.Test262.BigIntText
