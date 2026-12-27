import TestNegativeRawGrammar
import TestNegativeStrings

/-!
Lexical side conditions for source starts, comment ends, simple
identifier positions and literal assignments. For non-ASCII identifier
characters these are necessary exclusions only. In particular U+2E2F is
Pattern_Syntax despite being a modifier letter, and U+180E is a format
control distinct from ZWNJ and ZWJ. No general Unicode tables are assumed.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.LexicalErrors

abbrev Input := List Char

inductive Slot where
  | first | rest
  deriving Repr

def asciiStart (n : Nat) : Bool :=
  n == 36 || n == 95 || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)

def asciiCode : Slot → Nat → Bool
  | .first, n => asciiStart n
  | .rest, n => asciiStart n || (48 ≤ n && n ≤ 57)

def joinCode : Slot → Nat → Bool
  | .first, n => n != 0x200c && n != 0x200d
  | .rest, _ => true

structure IdentifierCode (slot : Slot) (n : Nat) : Prop where
  ascii : n < 128 → asciiCode slot n = true
  joiner : joinCode slot n = true
  noBreakSpace : n ≠ 0xa0
  notSeparator : n ≠ 0x2028 ∧ n ≠ 0x2029
  notMvs : n ≠ 0x180e
  notTilde : n ≠ 0x2e2f
  range : n ≤ 0x10ffff

def codeAllowed (slot : Slot) (n : Nat) : Bool :=
  (!decide (n < 128) || asciiCode slot n) && joinCode slot n &&
  decide (n ≠ 0xa0) && decide (n ≠ 0x2028) && decide (n ≠ 0x2029) &&
  decide (n ≠ 0x180e) && decide (n ≠ 0x2e2f) && decide (n ≤ 0x10ffff)

theorem IdentifierCode.checked {slot n} (ok : IdentifierCode slot n) :
    codeAllowed slot n = true := by
  have accepted : (!decide (n < 128) || asciiCode slot n) = true := by
    by_cases small : n < 128
    · rw [ok.ascii small, Bool.or_true]
    · rw [decide_eq_false small]; rfl
  unfold codeAllowed
  rw [accepted, ok.joiner, decide_eq_true ok.noBreakSpace,
    decide_eq_true ok.notSeparator.1, decide_eq_true ok.notSeparator.2,
    decide_eq_true ok.notMvs, decide_eq_true ok.notTilde, decide_eq_true ok.range]
  rfl

theorem neither_tilde {slot} : ¬ IdentifierCode slot 0x2e2f := fun h => h.notTilde rfl
theorem neither_mvs {slot} : ¬ IdentifierCode slot 0x180e := fun h => h.notMvs rfl
theorem initial_joiner {n} (join : n = 0x200c ∨ n = 0x200d) : ¬ IdentifierCode .first n := by
  intro h
  have bad := h.joiner
  cases join with
  | inl h | inr h => cases h; cases bad

/-- The star of the opener is not included when searching for a closer. -/
inductive Closed : Input → Prop where
  | here : Closed ('*' :: '/' :: tail)
  | later : Closed tail → Closed (c :: tail)

private def closeStart : Input → Bool
  | '*' :: '/' :: _ => true
  | _ => false

def closed : Input → Bool
  | [] => false
  | c :: tail => closeStart (c :: tail) || closed tail

theorem Closed.checked {cs} (ok : Closed cs) : closed cs = true := by
  induction ok with
  | here => rfl
  | later _ ih => rw [closed, ih, Bool.or_true]

private theorem closeStart_sound {cs} (yes : closeStart cs = true) : Closed cs := by
  unfold closeStart at yes
  split at yes
  · exact .here
  · cases yes

theorem closed_iff {cs} : closed cs = true ↔ Closed cs := by
  refine ⟨?_, Closed.checked⟩
  induction cs with
  | nil => intro h; cases h
  | cons c tail ih =>
    rw [closed, Bool.or_eq_true]
    rintro (yes | later)
    · exact closeStart_sound yes
    · exact .later (ih later)

inductive Gap where
  | quote | htmlClose | regexp
  deriving Repr

def expected : Gap → Bool
  | .quote | .htmlClose => true
  | .regexp => false

inductive Target where
  | reference | literal
  deriving Repr

inductive Claim where
  | identifier (slot : Slot) (code : Nat)
  | literal (c : Strings.Claim)
  | pair (p : RawErrors.Pair)
  | comment (tail : Input)
  | hashbang (h : RawErrors.Hashbang)
  | start (c : Char)
  | assignment (lhs : Target)
  | gap (role : Gap) (lineBreak : Bool)
  deriving Repr

inductive Permitted (strict : Bool) : Claim → Prop where
  | identifier : IdentifierCode slot code → Permitted strict (.identifier slot code)
  | literal : Strings.Permitted strict c → Permitted strict (.literal c)
  | pair : p.Valid → Permitted strict (.pair p)
  | comment : Closed tail → Permitted strict (.comment tail)
  | hashbang : h.Valid → Permitted strict (.hashbang h)
  | start : c ≠ '=' → c ≠ '?' → Permitted strict (.start c)
  | assignment : Permitted strict (.assignment .reference)
  | gap : br = expected g → Permitted strict (.gap g br)

def permitted (strict : Bool) : Claim → Bool
  | .identifier slot n => codeAllowed slot n
  | .literal c => Strings.permitted strict c
  | .pair p => p.valid
  | .comment tail => closed tail
  | .hashbang h => h.valid
  | .start c => decide (c ≠ '=') && decide (c ≠ '?')
  | .assignment .reference => true
  | .assignment .literal => false
  | .gap g br => decide (br = expected g)

theorem Permitted.checked {strict claim} (ok : Permitted strict claim) :
    permitted strict claim = true := by
  cases ok with
  | identifier good => exact good.checked
  | literal good => exact good.checked
  | pair good => exact RawErrors.Pair.valid_iff.mpr good
  | comment good => exact good.checked
  | hashbang good => exact RawErrors.Hashbang.valid_iff.mpr good
  | start a b => rw [permitted, decide_eq_true a, decide_eq_true b]; rfl
  | assignment => rfl
  | gap e => exact decide_eq_true e

theorem Permitted.sloppy {claim} (h : Permitted true claim) : Permitted false claim := by
  cases h with
  | identifier good => exact .identifier good
  | literal good => exact .literal good.sloppy
  | pair good => exact .pair good
  | comment good => exact .comment good
  | hashbang good => exact .hashbang good
  | start a b => exact .start a b
  | assignment => exact .assignment
  | gap e => exact .gap e

end JsProof.Test262.Negative.LexicalErrors
