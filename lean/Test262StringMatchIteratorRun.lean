import Test262StringMatchIteratorClone

/-! The three observations of matchValidator are entry comparison,
SameValue index and SameValue input. compareIterator performs an extra
next() after its last validator and requires undefined and done. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatchIterator
open Values (Text Number)
open Objects.ArraySearch (limit)
open Objects.Strings
open MatchCreation (Input)
open RegExpIteration (Match Cursor Validates results)

structure Program where
  subject : Text
  arg : Input
  tests : List Match
  deriving Repr, Lean.ToExpr

def Matches (actual expected : Match) :=
  actual.entries = expected.entries ∧ expected.index ≤ limit ∧
  (Number.ofNat actual.index).sameValue (.ofNat expected.index) = true ∧
  actual.subject = expected.subject

inductive Compared (s q : Text) : Cursor → List Match → Prop
  | done : RegExpIteration.next s q c = (.undefined,.done) → Compared s q c []
  | yieldOne : RegExpIteration.next s q c = (.result item,t) →
      Matches item expected → Compared s q t rest → Compared s q c (expected :: rest)

variable {s q : Text} {c t : Cursor} {a b : Match} {xs : List Match}

theorem position (short : s.length < limit)
    (step : RegExpIteration.next s q c = (.result a,t)) : a.index ≤ limit := by
  cases c with
  | done => cases step
  | ready i =>
    rw [RegExpIteration.next] at step
    split at step
    next => cases step
    next j found =>
      cases step
      exact Nat.le_trans (Occurrence.bounded (Replacement.first_iff.mp found).2.1)
        (Nat.le_of_lt short)

theorem validator_iff (small : a.index ≤ limit) : Matches a b ↔ a = b := by
  constructor
  · rintro ⟨entries,le,same,subject⟩
    have eq := Number.natural_injective (Nat.le_trans small (by decide))
      (Nat.le_trans le (by decide)) ((Number.sameValue_iff ..).mp same)
    cases a; cases b
    dsimp only at entries eq subject
    cases entries; cases eq; cases subject; rfl
  · intro eq
    cases eq
    exact ⟨rfl,small,(Number.sameValue_iff ..).mpr rfl,rfl⟩

theorem compared_iff (short : s.length < limit) :
    Compared s q c xs ↔ Validates s q c xs := by
  induction xs generalizing c with
  | nil =>
    constructor
    · rintro ⟨step⟩; exact .complete step
    · rintro ⟨step⟩; exact .done step
  | cons x rest ih =>
    constructor
    · intro pf
      cases pf with
      | yieldOne step matchOne tail =>
        have eq := (validator_iff (position short step)).mp matchOne
        cases eq
        exact .yieldOne step (ih.mp tail)
    · intro pf
      cases pf with
      | yieldOne step tail =>
        exact .yieldOne step ((validator_iff (position short step)).mpr rfl) (ih.mpr tail)

def check (p : Program) :=
  Objects.Strings.allowed p.subject &&
  decide (p.subject.length < limit ∧ results p.subject p.arg.source = p.tests)

structure Verified (p : Program) : Prop where
  launch : StringMatchCreation.Launched pristine (.primitive (.text p.subject)) p.arg
    (original p.subject p.arg)
  cloned : Cloned p.subject p.arg (matcher p.subject p.arg)
  short : p.subject.length < limit
  compared : Compared p.subject (matcher p.subject p.arg).source (.ready 0) p.tests

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  have plain := (MatchCreation.source (StringFlags.ops first.2.scope).strings
    first.2.heap p.arg).2.1
  constructor
  · rintro ⟨ok,short,eq⟩
    exact ⟨launched ok _,cloned ok _,short,(compared_iff short).mpr
      ((RegExpIteration.validates_iff short plain).mp eq)⟩
  · intro proof
    exact ⟨allowed_iff.mpr proof.launch.converted.1,proof.short,
      (RegExpIteration.validates_iff proof.short plain).mpr
        ((compared_iff proof.short).mp proof.compared)⟩

theorem verified (ok : check p = true) : Verified p := verified_iff.mp ok

end JsProof.Test262.StringMatchIterator
