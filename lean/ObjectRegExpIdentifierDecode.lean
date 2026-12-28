import Test262UnicodeNames

/-! ECMA-262 (2025) §§12.7 and 22.2.1. Raw text is in UTF-16. A
regular expression name combines adjacent fixed lead/trail escapes
even without the u flag. A dot property token uses IdentifierName,
which has no two-escape production. A braced escape never contributes
one half of the fixed pair production. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpIdentifier
open Values (Text)

def digit (u : Nat) : Option Nat :=
  if 48 ≤ u ∧ u ≤ 57 then some (u - 48)
  else if 65 ≤ u ∧ u ≤ 70 then some (u - 55)
  else if 97 ≤ u ∧ u ≤ 102 then some (u - 87)
  else none

def fixed : Text → Option (Nat × Text)
  | a :: b :: c :: d :: tail => do
    return (((16 * (← digit a) + (← digit b)) * 16 + (← digit c)) * 16 + (← digit d), tail)
  | _ => none

def brace (acc : Nat) : Text → Option (Nat × Text)
  | [] => none
  | 125 :: tail => some (acc,tail)
  | c :: tail => do
    let a := 16 * acc + (← digit c)
    guard (a ≤ 0x10ffff)
    brace a tail

def paired (first : Nat) (suffix : Text) : Option (Nat × Text) → Nat × Text
  | some (v,rest) => if Text.SurrogatePair first v then (Text.pairPoint first v,rest)
      else (first,suffix)
  | _ => (first,suffix)

def join (regexp : Bool) (first : Nat) (suffix : Text) : Nat × Text :=
  if regexp then
    match suffix with
    | 92 :: 117 :: tail => paired first suffix (fixed tail)
    | _ => (first,suffix)
  else (first,suffix)

def point (regexp : Bool) : Text → Option (Nat × Text)
  | 92 :: 117 :: 123 :: c :: tail => do brace (← digit c) tail
  | 92 :: 117 :: tail => do
    let (u,rest) ← fixed tail
    return join regexp u rest
  | 92 :: _ => none
  | [] => none
  | [u] => some (u,[])
  | a :: b :: tail =>
    if Text.SurrogatePair a b then some (Text.pairPoint a b,tail)
    else some (a,b :: tail)

theorem pair_escape (ok : fixed tail = some (v,rest)) (pair : Text.SurrogatePair u v) :
    join true u (92 :: 117 :: tail) = (Text.pairPoint u v,rest) := by
  change paired u (92 :: 117 :: tail) (fixed tail) = _
  rw [ok,paired,ite_eq_left pair]

theorem property_escape (u : Nat) (suffix : Text) :
    join false u suffix = (u,suffix) := rfl

def points (regexp : Bool) : Nat → Text → Option (List Nat)
  | _,[] => some []
  | n+1,c :: cs => do
    let (u,rest) ← point regexp (c :: cs)
    return u :: (← points regexp n rest)
  | _,_ => none

inductive Spells (regexp : Bool) : Nat → Text → List Nat → Prop where
  | nil : Spells regexp n [] []
  | cons : point regexp (c :: cs) = some (u,rest) → Spells regexp n rest tail →
      Spells regexp (n+1) (c :: cs) (u :: tail)

theorem points_iff : points mode n s = some ps ↔ Spells mode n s ps := by
  constructor
  · induction n generalizing s ps with
    | zero =>
      cases s with
      | nil => intro h;cases h;exact .nil
      | cons => intro h;cases h
    | succ n ih =>
      cases s with
      | nil => intro h;cases h;exact .nil
      | cons c cs =>
        rw [points]
        cases eq : point mode (c :: cs) with
        | none => intro h;cases h
        | some p =>
          obtain ⟨u,rest⟩ := p
          dsimp only [Bind.bind,Option.bind]
          cases later : points mode n rest with
          | none => intro h;cases h
          | some => intro h;cases h;exact .cons eq (ih later)
  · intro h
    induction h with
    | nil => cases ‹Nat› <;> rfl
    | cons step _ ih =>
      rw [points,step]
      dsimp only [Bind.bind,Option.bind]
      rw [ih]
      rfl

theorem Spells.unique (a : Spells mode n s ps) (b : Spells mode n s qs) : ps = qs :=
  Option.some.inj ((points_iff.mpr a).symm.trans (points_iff.mpr b))

end JsProof.Objects.RegExpIdentifier
