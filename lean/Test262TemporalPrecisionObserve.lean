import Test262TemporalPrecisionOptions
import ObjectTemporalProjection

/-!
Check every getter expectation in order or all ten fields in the
pinned assertDuration helper. The expected value is not used to choose
the direction, rounding mode, increment or duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)

inductive Expect where
  | helper (fields : List Literal)
  | getters (fields : List (String × Int))
  deriving Repr, Lean.ToExpr

def Expect.helperBit : Expect → Bool
  | .helper _ => true
  | .getters _ => false

def see (d : Duration) (pair : String × Int) :=
  (Literal.integer pair.2).safe &&
  decide (Projection.duration d pair.1 = some (.integer pair.2))

def observe (d : Duration) : Expect → Bool
  | .helper fields => TemporalHelpers.check (.duration d) .duration fields
  | .getters xs => !xs.isEmpty && xs.all (see d)

inductive Observed (d : Duration) : Expect → Prop where
  | helper : TemporalHelpers.Matches (.duration d) .duration xs → Observed d (.helper xs)
  | getters : xs.isEmpty = false →
      (∀ p ∈ xs, (Literal.integer p.2).Exact ∧
        Projection.duration d p.1 = some (.integer p.2) ∧
        (Projection.Scalar.integer p.2).value = (Literal.integer p.2).value) →
      Observed d (.getters xs)

theorem inspected {d exp} (ok : observe d exp = true) : Observed d exp := by
  cases exp with
  | helper xs => exact .helper (TemporalHelpers.matches_check ok)
  | getters xs =>
    rw [observe,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
    refine .getters ok.1 ?_
    intro p mem
    have h := ok.2 p mem
    rw [see,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨Literal.exact_value h.1,h.2,rfl⟩

structure Query where
  since : Bool
  bag : Bag
  expect : Expect
  deriving Repr, Lean.ToExpr

def evaluate (q : Query) (a b : Point) : Option Duration := do
  let s ← q.bag.settings a.payload.family
  Precision.compute q.since s a.payload b.payload

def test (q : Query) (a b : Point) :=
  (evaluate q a b).any (fun d => observe d q.expect)

structure Correct (q : Query) (a b : Point) (d : Duration) (s : Settings) : Prop where
  settings : q.bag.settings a.payload.family = some s
  semantics : Precision.Derivation q.since s a.payload b.payload d
  valid : d.valid = true
  observed : Observed d q.expect

theorem correct {q a b} (ok : test q a b = true) :
    ∃ d s, Correct q a b d s := by
  unfold test at ok
  cases actual : evaluate q a b with
  | none => rw [actual] at ok; cases ok
  | some d =>
    rw [actual] at ok
    obtain ⟨s,settings,computed⟩ := Exact.next (x := q.bag.settings a.payload.family)
      (f := fun s => Precision.compute q.since s a.payload b.payload) actual
    have sem := (Precision.computed (settings_bound settings).1 computed).2
    exact ⟨d,s,settings,sem,sem.valid,inspected ok⟩

end JsProof.Test262.TemporalPrecision
