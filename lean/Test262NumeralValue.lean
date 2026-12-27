import Test262NumeralSeparator

/-!
ES2025 §§12.9.3.1–3, 13.5.4–5. Read literal spellings rather than
StringNumericLiterals. There is no trim, sign, empty string or Infinity
production here. Unary minus applies to the rounded value, even for zero.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Numeral
open Values

structure Shape where
  base : Nat
  legacy : Bool
  digits : Text

/-- A leading zero followed by an unseparated decimal digit selects
legacy notation. An 8 or 9 in the integer part switches to decimal and
allows a fraction or exponent. A plain octal run cannot have either. -/
def legacy (s : Text) : Option Shape :=
  let oct := NumericText.scan 8 0 0 s
  if oct.rest.isEmpty then some ⟨8,true,s⟩
  else if oct.rest.head?.any (digitAt 10) &&
          !(NumericText.scan 10 0 0 oct.rest).rest.head?.any (· == 95) then
    some ⟨10,true,s⟩
  else none

def shape : Text → Option Shape
  | [] => none
  | 48 :: 120 :: t | 48 :: 88 :: t => some ⟨16,false,t⟩
  | 48 :: 98 :: t | 48 :: 66 :: t => some ⟨2,false,t⟩
  | 48 :: 111 :: t | 48 :: 79 :: t => some ⟨8,false,t⟩
  | 48 :: 95 :: _ => none
  | 48 :: u :: t =>
    if digitAt 10 u then legacy (48 :: u :: t)
    else some ⟨10,false,48 :: u :: t⟩
  | u :: t => if digitAt 10 u || u == 46 then some ⟨10,false,u :: t⟩ else none

def magnitude (base : Nat) (s : Text) : Option NumericText.Literal :=
  if base = 10 then NumericText.decimal s else NumericText.integer base s

/-- A missing or out of range parse is not a Number. This differs from
ToNumber on a string, which maps invalid strings to NaN.
Inspect the spelling first. Modern literals reduce even with an
abstract Script mode, so a single kernel proof can cover both variants. -/
def value (strict : Bool) (s : Text) : Option Number := do
  let a ← shape s
  guard (!(a.legacy && strict))
  let ds ← strip a.base false a.digits
  let lit ← magnitude a.base ds
  NumericText.evaluate (some lit)

def Denotes (strict : Bool) (s : Text) (x : Number) : Prop :=
  ∃ a ds lit, shape s = some a ∧ (strict && a.legacy) = false ∧
    Spelling a.base false a.digits ds ∧ magnitude a.base ds = some lit ∧
    NumericText.Value (some lit) x

variable {strict : Bool} {s : Text} {x y : Number}

theorem value_iff : value strict s = some x ↔ Denotes strict s x := by
  constructor
  · intro h
    rw [value] at h
    cases ha : shape s with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      change (do
        guard (!(a.legacy && strict))
        let ds ← strip a.base false a.digits
        let lit ← magnitude a.base ds
        NumericText.evaluate (some lit)) = some x at h
      rw [Bool.and_comm a.legacy strict] at h
      cases mode : strict && a.legacy with
      | true => rw [mode] at h; cases h
      | false =>
        rw [mode] at h
        cases hd : strip a.base false a.digits with
        | none => rw [hd] at h; cases h
        | some ds =>
          rw [hd] at h
          change (do
            let lit ← magnitude a.base ds
            NumericText.evaluate (some lit)) = some x at h
          cases hl : magnitude a.base ds with
          | none => rw [hl] at h; cases h
          | some lit =>
            rw [hl] at h
            exact ⟨a,ds,lit,ha,mode,spelling hd,hl,(NumericText.evaluate_iff _ _).mp h⟩
  · rintro ⟨a,ds,lit,ha,mode,hd,hl,h⟩
    rw [value,ha]
    change (do
      guard (!(a.legacy && strict))
      let ds ← strip a.base false a.digits
      let lit ← magnitude a.base ds
      NumericText.evaluate (some lit)) = some x
    rw [Bool.and_comm a.legacy strict,mode,hd.result]
    change (do
      let lit ← magnitude a.base ds
      NumericText.evaluate (some lit)) = some x
    rw [hl]
    exact (NumericText.evaluate_iff _ _).mpr h

theorem Denotes.unique (a : Denotes strict s x) (b : Denotes strict s y) : x = y :=
  Option.some.inj ((value_iff.mpr a).symm.trans (value_iff.mpr b))

theorem Denotes.not_nan (h : Denotes strict s x) : x ≠ .nan := by
  obtain ⟨_,_,lit,_,_,_,_,v⟩ := h
  cases lit with
  | integer _ => exact Decimal.Rounded.not_nan v
  | decimal _ _ _ => exact v.2.2.not_nan
  | infinity b =>
    cases b <;> cases v <;> intro h <;> cases h

theorem strict_implies_sloppy (h : Denotes true s x) : Denotes false s x := by
  obtain ⟨a,ds,lit,ha,_,digits,m,v⟩ := h
  exact ⟨a,ds,lit,ha,rfl,digits,m,v⟩

theorem strict_legacy {a : Shape} (ha : shape s = some a) (old : a.legacy = true) :
    value true s = none := by
  unfold value
  rw [ha]
  obtain ⟨base,flag,digits⟩ := a
  change flag = true at old
  cases old
  rfl

end JsProof.Test262.Numeral
