import ObjectRegExpBadFixed

/-! Escape restrictions for /u, with no captures in the admitted
invalid patterns. A nonzero decimal has no binding outside a class
and is not a ClassEscape inside. A zero followed by a digit cannot
be the Null escape. The flags rule never enables Annex B here. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEarlyEscape
open Values (Text)

def decimal (u : Nat) : Bool := 48 ≤ u && u ≤ 57
def alphabetic (u : Nat) : Bool := (65 ≤ u && u ≤ 90) || (97 ≤ u && u ≤ 122)
def bare (u : Nat) := alphabetic u || decimal u || u == 46
def payload (u : Nat) := bare u || [95,123,125,44].contains u

def missingHex : Text → Bool
  | [] | [_] => true
  | [a,b] => !(RegExpBadFixed.isHex a && RegExpBadFixed.isHex b)
  | _ => false

inductive HexDefect : Text → Prop where
  | empty : HexDefect []
  | short : HexDefect [a]
  | left : RegExpIdentifier.digit a = none → HexDefect [a,b]
  | right : RegExpIdentifier.digit b = none → HexDefect [a,b]

theorem hex_iff : missingHex s = true ↔ HexDefect s := by
  constructor
  · intro hit
    unfold missingHex at hit
    split at hit
    next => exact .empty
    next => exact .short
    next a b =>
      cases l : RegExpIdentifier.digit a with
      | none => exact .left l
      | some _ =>
        cases r : RegExpIdentifier.digit b with
        | none => exact .right r
        | some _ => unfold RegExpBadFixed.isHex at hit;rw [l,r] at hit;cases hit
    next => cases hit
  · intro bad
    cases bad with
    | empty | short => rfl
    | left no => rw [missingHex];unfold RegExpBadFixed.isHex;rw [no];rfl
    | right no =>
      rw [missingHex];unfold RegExpBadFixed.isHex;rw [no]
      exact congrArg (!·) (Bool.and_false _)

-- Exclude B, D, P, S and W, which have their own productions.
abbrev InvalidUpper (u : Nat) :=
  65 ≤ u ∧ u ≤ 90 ∧ [66,68,80,83,87].contains u = false

abbrev EscapeFault (inClass : Bool) (u : Nat) (t : Text) :=
  (u = 45 ∧ inClass = false) ∨ InvalidUpper u ∨
  (u = 99 ∧ t.head?.any alphabetic = false) ∨ (u = 120 ∧ missingHex t = true) ∨
  (u = 48 ∧ t.head?.any decimal = true) ∨
  (49 ≤ u ∧ u ≤ 57 ∧ t.all decimal = true)

theorem valid_null : ¬EscapeFault b 48 [] := by cases b <;> decide
theorem valid_hyphen : ¬EscapeFault true 45 [] := by decide

theorem missing_control (no : s.head?.any alphabetic = false) :
    EscapeFault b 99 s := .inr (.inr (.inl ⟨rfl,no⟩))

theorem missing_hex (bad : HexDefect s) : EscapeFault b 120 s :=
  .inr (.inr (.inr (.inl ⟨rfl,hex_iff.mpr bad⟩)))

end JsProof.Objects.RegExpEarlyEscape
