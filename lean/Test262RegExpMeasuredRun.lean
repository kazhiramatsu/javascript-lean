import Test262RegExpMeasuredObservation

/-! Each row has fresh, closed literal operands. The reader permits at most
one declaration and disallows references outside its immediate observations.
No other row can observe discarded allocations or the local binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)

open StringScripts (World)

structure Row where
  expr : Expr
  goal : Goal
  deriving Lean.ToExpr

def run (r : Row) : Option World := do
  let (v,h) ← evaluate r.expr StringPattern.initial
  observe v h r.goal

def Ran (r : Row) (t : World) :=
  ∃ v h, Evaluated r.expr StringPattern.initial v h ∧ Observed v h r.goal t

theorem ran (ok : run r = some t) : Ran r t := by
  obtain ⟨⟨v,h⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨v,h,evaluated hit,observed done⟩

abbrev Program := List Row

def every (rs : Program) := rs.all (fun r => (run r).isSome)

def check (p : Program) := !p.isEmpty && every p

inductive All : Program → Prop where
  | empty : All []
  | step : Ran r t → All rs → All (r::rs)

def Verified (p : Program) := p ≠ [] ∧ All p

theorem executed (ok : every xs = true) : All xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : run x with
    | none => change (run x).isSome = true at yes;rw [hit] at yes;cases yes
    | some v => exact .step (ran hit) (ih rest)

theorem add (left : All xs) (right : All ys) : All (xs ++ ys) := by
  induction left with
  | empty => exact right
  | step h _ ih => exact .step h ih

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨more,steps⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(fun empty => by cases empty;cases more),executed steps⟩

end JsProof.Test262.RegExpMeasured
