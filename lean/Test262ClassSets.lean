import RegExpClassInputs
import RegExpPropertySpelling
import Test262Source

/-!
A printable grammar for the two-operand v-mode cases of
testExtendedCharacterClass in regExpUtils.js. RegExp syntax and the
diagnostic literal are both reconstructed. The diagnostic is unused on
every successful path. There is no interpolation or free source splice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ClassSets
open RegExp.Sets
open RegExp.Property.Spelling (hex lines close)

def spelling : Operand → String
  | .underscore => "_"
  | .digit => "\\d"
  | .range => "[0-9]"
  | .hexDigit => "\\p{ASCII_Hex_Digit}"
  | .keycap => "\\p{Emoji_Keycap_Sequence}"
  | .alternatives => "\\q{0|2|4|9\\uFE0F\\u20E3}"

def separator : RegExp.Sets.Op → String
  | .union => ""
  | .intersection => "&&"
  | .difference => "--"

def pattern (p : Pattern) :=
  "[" ++ spelling p.left ++ separator p.op ++ spelling p.right ++ "]"

-- No raw quote, backslash, or ASCII line terminator can enter the literal.
-- Other characters use a single Unicode escape at the appropriate width.
def printable (n : Nat) : Bool :=
  decide (128 ≤ n ∨ (32 ≤ n ∧ n < 127 ∧ n ≠ 34 ∧ n ≠ 92))

def escape (n : Nat) : List Char :=
  if n < 128 then [Char.ofNat n] else
  let low := [hex (n/4096),hex (n/256),hex (n/16),hex n]
  if n < 0x10000 then ['\\','u'] ++ low else
  let high := if n < 0x100000 then [hex (n/65536)] else [hex (n/1048576),hex (n/65536)]
  ['\\','u','{'] ++ high ++ low ++ ['}']

def literal (s : List Nat) := ['"'] ++ s.flatMap escape ++ ['"']

def array (xs : List (List Nat)) :=
  "[" ++ String.ofList (lines literal true xs) ++ close xs.isEmpty

structure Program where
  regexp : Pattern
  yes : List (List Nat)
  no : List (List Nat)
  deriving Repr, Lean.ToExpr

def Program.source (s : Program) : String :=
  let pat := pattern s.regexp
  "\n\ntestExtendedCharacterClass({\n  regExp: /^" ++ pat ++ "+$/v,\n  expression: \"" ++
    pat ++ "\",\n  matchStrings: " ++ array s.yes ++ ",\n  nonMatchStrings: " ++
    array s.no ++ ",\n});\n"

def Program.safe (s : Program) :=
  s.yes.flatten.all printable && s.no.flatten.all printable

def Program.check (s : Program) :=
  s.safe && checks s.regexp true s.yes && checks s.regexp false s.no

-- The positive joined test may fail when there are no examples, in
-- which case the per-element loop has zero iterations. The negative
-- joined test must fail. No unproved fallback assertion earns credit.
structure Returns (s : Program) : Prop where
  safe : s.safe = true
  positive : Checks s.regexp true s.yes
  negative : Checks s.regexp false s.no

theorem returns {s : Program} (ok : s.check = true) : Returns s := by
  unfold Program.check at ok
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,checks_sound ok.1.2,checks_sound ok.2⟩

theorem Returns.positive_path {s : Program} (r : Returns s) :
    Matches s.regexp s.yes.flatten ∨ s.yes = [] := by
  have joined := r.positive.combined.outcome
  cases eq : s.yes with
  | nil => exact .inr rfl
  | cons a as =>
    rw [eq] at joined
    exact .inl (joined.mpr rfl)

theorem Returns.negative_path {s : Program} (r : Returns s) :
    ¬Matches s.regexp s.no.flatten := by
  intro h
  have imposs := r.negative.combined.outcome.mp h
  cases imposs

def Pass (strict : Bool) (effective : String) : Prop := ∃ header s,
  headerOK header = true ∧ effective = script strict (header ++ Program.source s) ∧ Returns s

theorem pass {raw header body : String} {s : Program}
    (bind : raw = header ++ body) (trivia : headerOK header = true)
    (spelled : body = s.source) (ok : s.check = true) :
    ∀ strict, Pass strict (script strict raw) := by
  intro strict
  refine ⟨header,s,trivia,?_,returns ok⟩
  rw [bind,spelled]

end JsProof.Test262.ClassSets
