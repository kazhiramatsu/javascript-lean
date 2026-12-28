import Test262TemporalRound
import ObjectTemporalRoundDuration

/-!
A table entry binds two expected duration arrays. Each expression
is evaluated with its own receiver and argument in source order.
A diagnostic label cannot supply the sign of the difference.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalDelta
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created Args Settings)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w t v z : World S} {r : Realm} {i j : ObjectId}
  {a b : Point} {m : Mode} {since hours strict : Bool}

structure Row where
  unit : Text
  forward : List Literal
  backward : List Literal
  deriving Repr, Lean.ToExpr

def site (a : Point) (since : Bool) : Site :=
  ⟨a.payload.family,if since then .since else .until⟩

def args (hours : Bool) (m : Mode) (x : Text) : Args :=
  ⟨x,ascii m.name,if hours then some (ascii "hours") else none⟩

def evaluate (since hours : Bool) (m : Mode) (a b : Point) (x : Text) : Option Duration := do
  guard ((args hours m x).accepts .difference a.payload.family)
  let u ← Options.unitName x
  Rounding.difference since hours m u a.payload b.payload

def test (since hours : Bool) (m : Mode) (a b : Point) (x : Text) (expected : List Literal) : Bool :=
  decide (1 ≤ expected.length ∧ expected.length ≤ 10) &&
    (evaluate since hours m a b x).any (fun d =>
      TemporalHelpers.check (.duration d) .duration (TemporalRound.pad 10 expected))

def both (since hours : Bool) (m : Mode) (a b : Point) (row : Row) :=
  let receiver := if since then b else a
  let other := if since then a else b
  test since hours m receiver other row.unit row.forward &&
    test since hours m other receiver row.unit row.backward

structure Correct (since hours : Bool) (m : Mode) (a b : Point) (x : Text)
    (expected : List Literal) (d : Duration) : Prop where
  size : 1 ≤ expected.length ∧ expected.length ≤ 10
  options : (args hours m x).accepts .difference a.payload.family = true
  semantics : ∃ u, Options.unitName x = some u ∧
    Rounding.DifferenceResult since hours m u a.payload b.payload d
  valid : d.valid = true
  asserted : TemporalHelpers.Matches (.duration d) .duration (TemporalRound.pad 10 expected)

theorem correct {x expected} (ok : test since hours m a b x expected = true) :
    ∃ d, Correct since hours m a b x expected d := by
  obtain ⟨size,h⟩ := Bool.and_eq_true_iff.mp ok
  cases e : evaluate since hours m a b x with
  | none => rw [e] at h;cases h
  | some d =>
    rw [e] at h
    obtain ⟨_,opts,rest⟩ := unpack e
    obtain ⟨u,found,ran⟩ := unpack rest
    have diff := Rounding.differs ran
    exact ⟨d,of_decide_eq_true size,guarded opts,⟨u,found,diff⟩,diff.valid,
      TemporalHelpers.matches_check h⟩

theorem Correct.observes {x xs d} (ok : Correct since hours m a b x xs d) :
    TemporalRound.pad 10 xs = d.fields.map Literal.integer :=
  TemporalHelpers.duration_result ok.asserted

end JsProof.Test262.TemporalDelta
