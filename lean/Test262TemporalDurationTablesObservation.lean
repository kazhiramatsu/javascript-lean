import Test262TemporalDurationTablesShift

/-!
A duration example must reach an actual payload. Each row checks
that payload against the helper fields or the epochNanoseconds
assertion shared by the loop. Both arrays are nonempty.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

structure Table where
  rows : List Row
  answer : Expect
  deriving Lean.ToExpr

def accepted (x : Payload) (sub : Bool) (answer : Expect) (row : Row) :=
  (operand row.arg).any fun d =>
    d.valid && (step sub d x).any fun y => agree (.object y) answer

def table (helper : Bool) (x : Payload) (sub : Bool) (tab : Table) :=
  decide (tab.answer.helper = helper ∧ 0 < tab.rows.length ∧ tab.rows.length ≤ Arrays.maxLength) &&
    tab.rows.all (accepted x sub tab.answer)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site} {i j fn : ObjectId}
  {d : Duration} {x y : Payload} {v : V} {a : Source} {row : Row} {sub : Bool}
variable {ans : Expect}

structure Evaluation (x : Payload) (sub : Bool) (a : Source) (answer : Expect)
    (d : Duration) (y : Payload) : Prop where
  read : operand a = some d
  valid : d.valid = true
  move : Advanced sub d x y
  result : agree (.object y) answer = true

theorem evaluated (ok : accepted x sub ans row = true) :
    ∃ d y, Evaluation x sub row.arg ans d y := by
  rw [accepted] at ok
  cases h : operand row.arg with
  | none => rw [h] at ok; cases ok
  | some d =>
    rw [h] at ok
    change (d.valid && (step sub d x).any _) = true at ok
    obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp ok
    cases k : step sub d x with
    | none => rw [k] at seen; cases seen
    | some y =>
      rw [k] at seen
      exact ⟨d,y,h,valid,advanced k,seen⟩

end JsProof.Test262.TemporalDurationTables
