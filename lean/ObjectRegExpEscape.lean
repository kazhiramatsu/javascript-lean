import ObjectRegExpEscapeHex

/-! ECMA-262 (2025) §§22.2.5.1 and 22.2.5.1.1. Escaping for insertion
in a pattern, separate from EscapeRegExpPattern for source display.
All special branches cover BMP code points. A supplementary code point
goes straight to UTF16EncodeCodePoint. An isolated surrogate is always
spelled as one UnicodeEscape. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEscape
open Values (Text)
open Strings.Unicode (Surrogate)
open Strings.Iteration (split)
open RegExpUnicode (points)

def alnum (u : Nat) := decide (48 ≤ u ∧ u ≤ 57 ∨ 65 ≤ u ∧ u ≤ 90 ∨ 97 ≤ u ∧ u ≤ 122)

def syntaxOrSolidus (u : Nat) :=
  [94,36,92,46,42,43,63,40,41,91,93,123,125,124,47].contains u

def punctuation (u : Nat) :=
  [44,45,61,60,62,35,38,33,37,58,59,64,126,39,96,34].contains u

def controls : Nat → Option Nat
  | 9 => some 116
  | 10 => some 110
  | 11 => some 118
  | 12 => some 102
  | 13 => some 114
  | _ => none

def control (u : Nat) := match controls u with
  | some letter => [92,letter]
  | none =>
    if punctuation u || Test262.NumericText.space u then
      if u < 256 then [92,120] ++ byte u else [92,117] ++ word u
    else [u]

def emit (first : Bool) (u : Nat) : Text :=
  if 65536 ≤ u then Text.encode u
  else if Surrogate u then [92,117] ++ word u
  else if first && alnum u then [92,120] ++ byte u
  else if syntaxOrSolidus u then [92,u]
  else control u

def build : Bool → List Nat → Text
  | _,[] => []
  | first,u :: xs => emit first u ++ build false xs

def escape (s : Text) := build true (points (split s))

theorem progress (first : Bool) (u : Nat) : emit first u ≠ [] := by
  rw [emit]
  split
  next => rw [Text.encode];split <;> intro h <;> cases h
  next =>
    split
    next => intro h;cases h
    next =>
      split
      next => intro h;cases h
      next =>
        split
        next => intro h;cases h
        next =>
          rw [control]
          cases controls u with
          | some => intro h;cases h
          | none =>
            dsimp only
            split
            next => split <;> intro h <;> cases h
            next => intro h;cases h

inductive Writes : Text → List Nat → Text → Prop where
  | endOfInput : Writes acc [] acc
  | next : Writes (acc ++ emit acc.isEmpty u) xs result → Writes acc (u :: xs) result

theorem after_first (acc : Text) (first : Bool) (u : Nat) :
    (acc ++ emit first u).isEmpty = false := by
  cases acc with
  | cons => rfl
  | nil =>
    have h := progress first u
    cases he : emit first u with
    | nil => exact False.elim (h he)
    | cons => rfl

theorem writes_iff : Writes acc xs result ↔ acc ++ build acc.isEmpty xs = result := by
  induction xs generalizing acc with
  | nil =>
    rw [build,List.append_nil]
    constructor
    · intro h;cases h;rfl
    · intro h;cases h;exact .endOfInput
  | cons u xs ih =>
    have hyp := ih (acc := acc ++ emit acc.isEmpty u)
    rw [after_first,List.append_assoc] at hyp
    constructor
    · intro h;cases h with | next tail => exact hyp.mp tail
    · intro h;exact .next (hyp.mpr h)

theorem escape_iff : escape s = out ↔ Writes [] (points (split s)) out :=
  (writes_iff (acc := []) (xs := points (split s)) (result := out)).symm

theorem no_split (pair : Text.SurrogatePair u v) (rest : Text) (first : Bool) :
    build first (points (split (u :: v :: rest))) =
      [u,v] ++ build false (points (split rest)) := by
  rw [(RegExpUnicode.paired pair rest).1,build,emit,
    ite_eq_left (Text.pairPoint_range pair).1,Strings.Unicode.encode_pair pair]

theorem isolated (surrogate : Surrogate u)
    (single : ∀ v ys, rest = v :: ys → ¬Text.SurrogatePair u v) (first : Bool) :
    build first (points (split (u :: rest))) =
      ([92,117] ++ word u) ++ build false (points (split rest)) := by
  have small : u < 65536 := Nat.lt_trans surrogate.2 (by decide)
  rw [(RegExpUnicode.single single).1,build,emit,ite_eq_right (Nat.not_le_of_gt small),
    ite_eq_left surrogate]

end JsProof.Objects.RegExpEscape
