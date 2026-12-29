import Test262TemporalCoercionDifference

/-!
Give each helper input a specified assertion. Five calls must end
at the numeric conversion or its range check. Both successful calls
must satisfy all ten source-supplied Duration fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {err : TypeErrorInfo} {strict since : Bool}

structure Answers where
  boolean : List Literal
  observed : List Literal
  deriving Repr, Lean.ToExpr

def quantity (n : Nat) : Fields := { amount := some (.ofNat n) }

def good (since : Bool) (a b : Point) (n : Nat) (fields : List Literal) : Bool :=
  ((quantity n).check a.payload.family).any fun cfg =>
    (calculate since cfg a.payload b.payload).any fun d =>
      TemporalHelpers.check (.duration d) .duration fields

structure Normal (since : Bool) (a b : Point) (n : Nat) (fields : List Literal) (d : Duration) :
    Prop where
  computation : ∃ cfg, Precision.Accepted (quantity n) a.payload.family cfg ∧
    Balanced since cfg a.payload b.payload d
  valid : d.valid = true
  inspected : TemporalHelpers.Matches (.duration d) .duration fields

theorem normal {n fields} (ok : good since a b n fields = true) :
    ∃ d, Normal since a b n fields d := by
  unfold good at ok
  cases chosen : (quantity n).check a.payload.family with
  | none => rw [chosen] at ok; cases ok
  | some cfg =>
    rw [chosen] at ok
    change (calculate _ _ _ _).any _ = true at ok
    cases done : calculate since cfg a.payload b.payload with
    | none => rw [done] at ok; cases ok
    | some d =>
      rw [done] at ok
      have chosen' := Precision.accepted chosen
      have h := calculated chosen'.lower done
      exact ⟨_,⟨_,chosen',h⟩,h.valid,TemporalHelpers.matches_check ok⟩

def replies (since : Bool) (a b : Point) (answers : Answers) :=
  good since a b 1 answers.boolean && good since a b 2 answers.observed

inductive Expected (answers : Answers) : InputCase → Except Fault (Nat × List Literal) → Prop where
  | nil : Expected answers .nil (.error .range)
  | yes : Expected answers .yes (.ok (1,answers.boolean))
  | no : Expected answers .no (.error .range)
  | symbol : Expected answers .symbol (.error .type)
  | big : Expected answers .big (.error .type)
  | empty : Expected answers .empty (.error .range)
  | observer : Expected answers .observer (.ok (2,answers.observed))

inductive Stopped : Objects.Completion Number → Fault → Prop where
  | type : Stopped .typeError .type
  | range : Increment.Evaluates (some value) none → Stopped (.normal value) .range

inductive Reply (since : Bool) (a b : Point) (answers : Answers) (c : InputCase) :
    Except Fault Duration → Prop where
  | error : Expected answers c (.error fault) → Stopped c.number fault →
      Reply since a b answers c (.error fault)
  | value : Expected answers c (.ok (n,fields)) → c.number = .normal (.ofNat n) →
      Normal since a b n fields d → Reply since a b answers c (.ok d)

theorem reply {answers} (ok : replies since a b answers = true) (c : InputCase) :
    ∃ out, Reply since a b answers c out := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
  cases c with
  | nil => exact ⟨_,.error .nil (.range (Increment.read_iff.mp rfl))⟩
  | no => exact ⟨_,.error .no (.range (Increment.read_iff.mp rfl))⟩
  | empty => exact ⟨_,.error .empty (.range (Increment.read_iff.mp rfl))⟩
  | big => exact ⟨_,.error .big .type⟩
  | symbol => exact ⟨_,.error .symbol .type⟩
  | yes =>
    obtain ⟨_,h⟩ := normal one
    exact ⟨_,.value .yes rfl h⟩
  | observer =>
    obtain ⟨_,h⟩ := normal two
    exact ⟨_,.value .observer rfl h⟩

end JsProof.Test262.TemporalCoercion
