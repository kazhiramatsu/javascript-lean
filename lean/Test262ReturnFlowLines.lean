import Test262ReturnFlowGuard
import Test262ReturnFlowTotal

/-!
A restricted line break places the following number in a dead expression statement. The same tokens on one line return the number. Each actual result is compared by the assertion helper, and the sequence is nonempty at the program boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open GeneratorMeta (V num)
open Completions (Scalar)
open BlockAbrupt (follow)

structure Line where
  separated : Bool
  number : Nat
  expected : Scalar
  message : Values.Text
  deriving Lean.ToExpr

def Line.body (q : Line) : TryFlow.Action Unit V :=
  if q.separated then follow (leave .undef) (TryFlow.value (num q.number))
  else leave (num q.number)

def Line.result (q : Line) := if q.separated then Objects.Value.undef else num q.number

theorem actual (q : Line) : Invocation .undef q.body () (.ok q.result) () := by
  unfold Line.body Line.result
  cases q.separated with
  | true => exact invoke_iff.mp (without_expression ..)
  | false => exact returns rfl _

def checkLine (q : Line) := Properties.same q.result (.primitive q.expected.datum)

inductive ObservedLines : List Line → Prop
  | empty : ObservedLines []
  | cons : Invocation .undef q.body () (.ok result) () →
      Properties.same result (.primitive q.expected.datum) = true →
      ObservedLines qs → ObservedLines (q::qs)

def checkLines : List Line → Bool
  | [] => true
  | x::xs => checkLine x && checkLines xs

theorem checkLines_iff {xs} : checkLines xs = true ↔ ObservedLines xs := by
  constructor
  · induction xs with
    | nil => exact fun _ => .empty
    | cons q qs ih =>
      rw [checkLines,Bool.and_eq_true]
      exact fun h => .cons (actual q) h.1 (ih h.2)
  · intro trace
    induction trace with
    | empty => rfl
    | cons call eq _ ih =>
      have same := Except.ok.inj (unique (actual _) call).1
      rw [checkLines,checkLine,same,eq,ih]
      rfl

inductive Program where
  | lines (first : Line) (rest : List Line)
  | bare (expected : Scalar)
  | counters (c : Counters)
  | sum (p : Total)
  deriving Lean.ToExpr

def check : Program → Bool
  | .lines a b => checkLines (a::b)
  | .bare expected => compare expected
  | .counters c => checkCounters c
  | .sum p => checkTotal p

def Observed : Program → Prop
  | .lines a b => ObservedLines (a::b)
  | .bare expected => BareDone expected
  | .counters c => CountersDone c
  | .sum p => TotalDone p

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | lines => exact checkLines_iff
  | bare => exact compare_iff
  | counters => exact checkCounters_iff
  | sum => exact checkTotal_iff

end JsProof.Test262.ReturnFlow
