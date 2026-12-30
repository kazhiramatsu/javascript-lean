import Test262TemporalSpanSeriesOptions

/-!
Compare each getter with the Number carried by the expected literal.
Retain the exact integer duration in the internal slots throughout.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)

/-- Twenty decimal digits suffice to fix the numeric literal's value.
In particular, not every displayed nanosecond count is exactly representable. -/
def integer : Literal → Bool
  | .integer n => decide (n.natAbs < 10^20)
  | _ => false

def numbers (xs : List Literal) := xs.map Literal.value

def observe (d : Duration) (xs : List Literal) :=
  xs.all integer && decide (numbers (d.fields.map Literal.integer) = numbers xs)

structure Observed (d : Duration) (xs : List Literal) : Prop where
  helper : TemporalHelpers.observe (.duration d) = some (.duration,d.fields.map Literal.integer)
  canonical : ∀ x ∈ xs, integer x = true
  same : numbers (d.fields.map Literal.integer) = numbers xs
  arity : xs.length = 10

theorem observed {d xs} (ok : observe d xs = true) : Observed d xs := by
  rw [observe,Bool.and_eq_true,Values.checked_all,decide_eq_true_eq] at ok
  have size := congrArg List.length ok.2
  rw [numbers,numbers,List.length_map,List.length_map,List.length_map] at size
  exact ⟨rfl,ok.1,ok.2,size.symm⟩

structure Query where
  since : Bool
  bag : Bag
  expect : List Literal
  deriving Repr, Lean.ToExpr

def diff (q : Query) (a b : Point) (u : Units) :=
  SpanSeries.compute q.since u a.offset b.offset a.payload b.payload

def test (q : Query) (a b : Point) :=
  (read q.bag a.payload.family).any (fun u => (diff q a b u).any (fun d => observe d q.expect))

structure Correct (q : Query) (a b : Point) (d : Duration) (s : Units) : Prop where
  settings : read q.bag a.payload.family = some s
  semantics : SpanSeries.Result q.since s a.offset b.offset a.payload b.payload d
  observed : Observed d q.expect

theorem correct {q a b} (ok : test q a b = true) : ∃ d s, Correct q a b d s := by
  unfold test at ok
  cases settings : read q.bag a.payload.family <;> rw [settings] at ok
  · cases ok
  rename_i u
  cases actual : diff q a b u <;> simp only [Option.any,actual] at ok
  · cases ok
  obtain ⟨_,_,info⟩ := explain settings
  exact ⟨_,_,settings,SpanSeries.result info.settings.precision.lower actual,observed ok⟩

end JsProof.Test262.TemporalSpanSeries
