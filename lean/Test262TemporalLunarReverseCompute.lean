import Test262TemporalLunarReverseBranch

/-!
The sum, difference and conditional expectation are all calculated
from calendar arithmetic. The unused result member of a row supplies
none of these values. Compare both ISO payloads through their own
calendar year plans, including the era fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarReverse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLunarDelta (Row table allowed room bag payload Built build Live family)

def test (q : Program) (x : Row) : Bool :=
  match createDate q.system .date x.start with
  | none => false
  | some a =>
    match shift q a x.amount false with
    | none => false
    | some b =>
      match shift q b x.amount true with
      | none => false
      | some c =>
        match expected q x a b with
        | none => false
        | some d => decide (c.read q.system .date = d.read q.system .date)

structure Result (q : Program) (x : Row) (a b c d : DateValue) : Prop where
  initial : createDate q.system .date x.start = some a
  forward : Shift.Applied q.system .date a x.amount false false (.normal b)
  backward : Shift.Applied q.system .date b x.amount true false (.normal c)
  predicate : Guarded q x b (correct q x b)
  selected : Expected q x a b d
  actual : decode q.system .date c.place.year (payload .date c) = some (d.read q.system .date)
  reference : decode q.system .date d.place.year (payload .date d) = some (d.read q.system .date)
  fields : c.read q.system .date = d.read q.system .date

variable {q : Program} {x : Row} {a b c d : DateValue} {duration : Amount}

theorem calculated (ok : test q x) : ∃ a b c d, Result q x a b c d := by
  unfold test at ok
  cases ha : createDate q.system .date x.start with
  | none => rw [ha] at ok; cases ok
  | some a =>
    rw [ha] at ok
    dsimp only at ok
    cases hb : shift q a x.amount false with
    | none => rw [hb] at ok; cases ok
    | some b =>
      rw [hb] at ok
      dsimp only at ok
      cases hc : shift q b x.amount true with
      | none => rw [hc] at ok; cases ok
      | some c =>
        rw [hc] at ok
        dsimp only at ok
        cases hd : expected q x a b with
        | none => rw [hd] at ok; cases ok
        | some d =>
          rw [hd] at ok
          have eq : c.read q.system .date = d.read q.system .date := of_decide_eq_true ok
          have add := shifted (Shift.opening ha) hb
          have sub := shifted add.kept hc
          have chosen := selected add.input hd
          have actual := sub.kept.read.1
          rw [eq] at actual
          exact ⟨a,b,c,d,ha,add,sub,branch add.kept,chosen,actual,
            (chosen.valid add.input).read.1,eq⟩

theorem Result.initialFields (h : Result q x a b c d) :
    Resolved (x.start.prepare q.system.eras .date) q.system .date a :=
  (created h.initial).2

end JsProof.Test262.TemporalLunarReverse
