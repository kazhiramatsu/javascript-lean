import TestNegativeScopeRead

/-!
Necessary conditions for raw Script input. No source preamble is inserted.
A hashbang is a pair of literal source characters at offset zero. A strict
directive must be spelled literally, and only the initial sequence of
standalone string statements contributes to the directive prologue.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.RawErrors

/-- All accepted spellings denote the same punctuation in a string escape.
    Only the first one is punctuation in the lexical grammar of a Script. -/
inductive Spelling where
  | literal | unicode | hex | octal
  deriving Repr

def literal : Spelling → Bool
  | .literal => true
  | _ => false

theorem literal_iff {x} : literal x = true ↔ x = .literal := by
  cases x <;> constructor <;> intro h <;> first | rfl | cases h

structure Hashbang where
  offset : Nat
  hash : Spelling
  bang : Spelling
  deriving Repr

def Hashbang.Valid (h : Hashbang) : Prop :=
  h.offset = 0 ∧ h.hash = .literal ∧ h.bang = .literal

def Hashbang.valid (h : Hashbang) : Bool :=
  decide (h.offset = 0) && literal h.hash && literal h.bang

theorem Hashbang.valid_iff {h : Hashbang} : h.valid = true ↔ h.Valid := by
  unfold valid Valid
  rw [Bool.and_eq_true, Bool.and_eq_true, literal_iff, literal_iff, decide_eq_true_eq, and_assoc]

inductive Directive where
  | useStrict | other
  deriving Repr

def strict : List Directive → Bool
  | [] => false
  | .useStrict :: _ => true
  | .other :: rest => strict rest

theorem strict_iff {ds} : strict ds = true ↔ Directive.useStrict ∈ ds := by
  induction ds with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cons d ds ih =>
    cases d with
    | useStrict => exact ⟨fun _ => .head ds, fun _ => rfl⟩
    | other =>
      constructor
      · intro h; exact .tail _ (ih.mp h)
      · intro h
        cases h with
        | tail _ rest => exact ih.mpr rest

/-- An ordinary IdentifierReference or the literal 'this' cannot be
    followed on the same line by another bare word except for an
    operator. Contextual introducers are deliberately not classified. -/
def simpleHead (w : Names.Spelled) : Bool :=
  (w.raw "this" || !Names.reserved w.text) &&
    !["async", "await", "yield", "let", "using"].any (fun x => decide (x = w.text))

def infixWord (w : Names.Spelled) : Bool := w.raw "in" || w.raw "instanceof"

structure Pair where
  left : Names.Spelled
  right : Names.Spelled
  split : Bool
  deriving Repr

def Pair.Valid (p : Pair) : Prop :=
  simpleHead p.left = true → p.split = true ∨ infixWord p.right = true

def Pair.valid (p : Pair) : Bool := !simpleHead p.left || p.split || infixWord p.right

theorem Pair.valid_iff {p : Pair} : p.valid = true ↔ p.Valid := by
  unfold valid Valid
  cases simpleHead p.left <;> cases p.split <;> cases infixWord p.right <;>
    decide

inductive Claim where
  | hashbang (h : Hashbang)
  | adjacent (p : Pair)
  | name (ds : List Directive) (target : Names.Requirement)
  deriving Repr

def Permitted : Claim → Prop
  | .hashbang h => h.Valid
  | .adjacent p => p.Valid
  | .name ds target => Names.Permitted (strict ds) target

def permitted : Claim → Bool
  | .hashbang h => h.valid
  | .adjacent p => p.valid
  | .name ds target => (Names.violation (strict ds) target).isNone

theorem accepted {q} (h : Permitted q) : permitted q = true := by
  cases q with
  | hashbang _ => exact Hashbang.valid_iff.mpr h
  | adjacent _ => exact Pair.valid_iff.mpr h
  | name ds target =>
    change Names.Permitted (strict ds) target at h
    rw [permitted, h.accepted]
    rfl

theorem strict_name {ds role s} (active : Directive.useStrict ∈ ds)
    (ok : Permitted (.name ds ⟨role, s⟩)) :
    Names.strictWord s.text = false ∧
    (role.writes = true → Names.restricted s.text = false) := by
  change Names.Permitted (strict ds) ⟨role, s⟩ at ok
  exact ⟨ok.contextual (strict_iff.mpr active), ok.writable (strict_iff.mpr active)⟩

end JsProof.Test262.Negative.RawErrors
