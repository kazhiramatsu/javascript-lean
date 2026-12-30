import ObjectTemporalHalfPointRatio
import Test262TemporalSpanSeries

/-!
Each block first calls until with the omitted options, then totals the
result against the receiver or an explicit first-of-month date. The
half-unit comparison is established before considering the round modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
variable {S : Type} {w t v z : World S} {i j k l fn g : ObjectId} {r : Realm}
  {a b : Point} {q : Nat} {u : Measure} {d : Duration} {strict since : Bool}

/-- The two spellings 1.5 and 2.5 are exact in binary64. -/
def Same (q : Nat) :=
  ∃ x, Decimal.Rounded false (10*q+5) 10 x ∧ Decimal.Rounded false (2*q+1) 2 x ∧
    x.finiteUnits = some (false,(2*q+1)*2^1073)

theorem same (h : q = 1 ∨ q = 2) : Same q := by
  rcases h with h | h <;> subst q
  · refine ⟨(Decimal.ofRatio false 15 10).getD .nan,
      (Decimal.ofRatio_iff ..).mp ?_,(Decimal.ofRatio_iff ..).mp ?_,?_⟩ <;> decide +kernel
  · refine ⟨(Decimal.ofRatio false 25 10).getD .nan,
      (Decimal.ofRatio_iff ..).mp ?_,(Decimal.ofRatio_iff ..).mp ?_,?_⟩ <;> decide +kernel

inductive Reference where
  | receiver
  | text (s : Text)
  deriving Repr, Lean.ToExpr

def reference (p : Point) : Reference → Bool
  | .receiver => decide (p.payload.family = .date ∨ p.payload.family = .dateTime ∨
      p.payload.family = .zonedDateTime)
  | .text s =>
    match p.payload with
    | .yearMonth day => decide (ISO.date s = some ({day with day:=1},[]))
    | _ => false

def plural (u : Measure) := ascii (u.name ++ "s")

def lookup (u : Measure) : Options.Lookup
  | .unit => some (plural u)
  | _ => none

def settings (u : Measure) :=
  (Options.readOrder .total .duration).any
    (fun plan => plan.all (fun s => decide (s.check .total (lookup u) = .next)))

def defaultSpan (a b : Point) : Option Duration := do
  let largest ← SpanSeries.usual a.payload.family
  Exact.compute false largest a.payload b.payload

def testTotal (u : Measure) (q : Nat) (a b : Point) (ref : Reference) :=
  decide (q = 1 ∨ q = 2) && reference a ref && settings u &&
    (defaultSpan a b).any (fun d => HalfPoint.interval u a.payload b.payload d q)

structure Total (u : Measure) (q : Nat) (a b : Point) (ref : Reference) (d : Duration) : Prop where
  start : reference a ref = true
  options : settings u = true
  computed : ∃ largest, SpanSeries.usual a.payload.family = some largest ∧
    Exact.Result false largest a.payload b.payload d
  valid : d.valid = true
  endpoint : HalfPoint.Endpoint u a.payload b.payload d q
  expected : Same q

theorem total {ref} (ok : testTotal u q a b ref = true) : ∃ d, Total u q a b ref d := by
  simp only [testTotal,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨size,start⟩,opts⟩,test⟩ := ok
  cases found : defaultSpan a b <;> rw [found] at test
  · cases test
  obtain ⟨unit,normal,calculated⟩ := Exact.next found
  have result := Exact.computed calculated
  exact ⟨_,start,opts,⟨_,normal,result⟩,result.valid,HalfPoint.endpoint test,same size⟩

end JsProof.Test262.TemporalHalfPoint
