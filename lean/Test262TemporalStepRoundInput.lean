import Test262TemporalStepRoundOptions

/-!
The helper observes the exact field vector, including zeros. The
ordinary assertions on epochNanoseconds compare the entire BigInt.
The choice of observation is tied to the harness imports.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStepRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Enters MemberLookup)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag Seen Entries)
open TemporalStringPrecision (Bound bound)
open Objects.Temporal.Options (Field Measure)
open TemporalLex (Reader take word string)
open Resolution (guard_true)
open TemporalHelpers (Helper)
open TemporalIncrement (Expr)
open TemporalRoundUnits (Added)
open Assign (bind_some_iff)

inductive Expected where
  | epoch (n : Int)
  | fields (helper : Helper) (values : List Literal)
  deriving Lean.ToExpr

def Expected.helper : Expected → Bool
  | .epoch _ => false
  | .fields .. => true

def matchesResult (v : Payload) : Expected → Bool
  | .epoch n => TemporalRound.observes .epoch v (.epoch n)
  | .fields h xs => TemporalHelpers.check v h xs

inductive Matches (v : Payload) : Expected → Prop where
  | epoch : TemporalRound.Observed .epoch v (.epoch n) → Matches v (.epoch n)
  | fields : TemporalHelpers.Matches v h xs → Matches v (.fields h xs)

structure Row where
  binding : Option String
  args : Args
  target : Expected
  deriving Lean.ToExpr

def test (helpers : Bool) (p : Point) (x : Row) : Bool :=
  decide (x.target.helper = helpers) && (amount x.args.increment).any fun n =>
    (StepRound.calculate (x.args.settings n) p.offset p.payload).any fun y =>
      matchesResult y x.target

structure Checked (helpers : Bool) (p : Point) (x : Row) (n : Option Number) (y : Payload) : Prop where
  helper : x.target.helper = helpers
  extracts : Extracts x.args n
  rounded : StepRound.Result (x.args.settings n) p.offset p.payload y
  assertion : Matches y x.target

variable {helpers : Bool} {p : Point} {x : Row} {y : Payload}

theorem matched {e} (ok : matchesResult y e = true) : Matches y e := by
  cases e with
  | epoch _ => exact .epoch (TemporalRound.observed ok)
  | fields _ _ => exact .fields (TemporalHelpers.matches_check ok)

theorem tested (ok : test helpers p x = true) : ∃ n y, Checked helpers p x n y := by
  obtain ⟨helpers,ok⟩ := Bool.and_eq_true_iff.mp ok
  cases input : amount x.args.increment with
  | none => rw [input] at ok; cases ok
  | some n =>
    rw [input] at ok
    dsimp only [Option.any] at ok
    cases eq : StepRound.calculate (x.args.settings n) p.offset p.payload with
    | none => rw [eq] at ok; cases ok
    | some y =>
      rw [eq] at ok
      exact ⟨_,_,of_decide_eq_true helpers,extracts input,StepRound.calculated eq,matched ok⟩

end JsProof.Test262.TemporalStepRound
