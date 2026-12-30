import Test262StringCasePointRead

/-! Each assertion follows the installed fromCodePoint method, default
Unicode conversion and codePointAt at the exact Number zero. Only
singleton images are admitted. All three calls preserve the same heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePoint
open Objects
open Values (Text Number)
open Strings.Casing (Direction)

open StringPointBulk (initial installed numeric)
open Strings.Casing (Direct)
open NumberOps (Exact)

def Test.check (t : Test) : Bool :=
  decide (t.input < 0x110000 ∧ t.expected < 0x110000 ∧
    t.direction.table.read t.input = [t.expected])

def Test.Verified (t : Test) : Prop :=
  Exact (.number (.ofNat t.input)) (Int.ofNat t.input) ∧
  StringCodes.Selected initial .points initial ∧
  StringCodes.Walk StringCalls.ops .points initial [] [numeric t.input]
    (.text (Text.encode t.input),initial) ∧
  Direct t.direction (Text.encode t.input) (Text.encode t.expected) ∧
  Strings.Casing.run t.direction StringCalls.ops initial (receiver t.input) =
    some (.ok (Text.encode t.expected),initial) ∧
  Text.PointAt (Text.encode t.expected) 0 t.expected ∧
  Strings.Position.run (.one .codePointAt) StringCalls.ops initial
    (receiver t.expected) [numeric 0] =
    some ⟨.normal (.number (.ofNat t.expected)),initial,
      [.text (receiver t.expected) (.normal (Text.encode t.expected)),
       .number (numeric 0) (.normal .posZero)]⟩ ∧
  Exact (.number (.ofNat t.expected)) (Int.ofNat t.expected)

theorem verified {t : Test} (ok : t.check = true) : t.Verified := by
  unfold Test.check at ok
  obtain ⟨a,b,c⟩ := of_decide_eq_true ok
  have act := maps a b c
  exact ⟨exact_number a,(point_call a).1,(point_call a).2,act,act.runs _ _,
    (observed b).1,position b _ _,exact_number b⟩

inductive Reads : String → List Test → Prop
  | assertion : parse s = some t → Reads s [t]
  | join : Reads a p → Reads b q → Reads (a ++ "\n" ++ b) (p ++ q)

inductive Runs : List Test → Prop
  | done : Runs []
  | step : t.Verified → Runs p → Runs (t :: p)

theorem Runs.append {p q : List Test} (left : Runs p) (right : Runs q) : Runs (p ++ q) := by
  induction left with
  | done => exact right
  | step head _ ih => exact .step head ih

theorem Runs.each {p : List Test} {t : Test} (all : Runs p) (found : t ∈ p) : t.Verified := by
  induction all with
  | done => cases found
  | step head _ ih =>
    cases found with
    | head => exact head
    | tail _ h => exact ih h

end JsProof.Test262.StringCasePoint
