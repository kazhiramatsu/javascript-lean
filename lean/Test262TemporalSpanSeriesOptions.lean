import ObjectTemporalSpanSeriesResult
import Test262TemporalPrecision
import Test262TemporalShiftSeries

/-!
Read largestUnit alongside the precision parameters. Lookups on the
function and literal forms follow ordinary object Get in algorithm order.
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

def request (b : Bag) : Option Request := do
  let first ← TemporalPrecision.text (b.lookup .largestUnit)
  let amount ← TemporalPrecision.numeric (b.lookup .roundingIncrement)
  let rounding ← TemporalPrecision.text (b.lookup .roundingMode)
  let smallest ← TemporalPrecision.text (b.lookup .smallestUnit)
  return ⟨first,smallest,amount,rounding⟩

def lookup (a : Request) : Options.Lookup
  | .largestUnit => a.largest
  | k => TemporalPrecision.optionText a.rest k

def ready (a : Request) (s : Step) : Bool :=
  match s with
  | .get .roundingIncrement => (Increment.read a.rest.amount).isSome
  | _ => decide (s.check .difference (lookup a) = .next)

def read (b : Bag) (f : Family) : Option Units := do
  let a ← request b
  let plan ← Options.readOrder .difference f
  guard (plan.all (ready a))
  a.resolve f

inductive Trace (w : World S) (i : ObjectId) (b : Bag) (a : Request) : List Step → Prop where
  | done : Trace w i b a []
  | more : Inspect w i b s → ready a s = true → Trace w i b a tail → Trace w i b a (s::tail)

variable {S : Type} {r : Realm} {w : World S} {fn i : ObjectId} {b : Bag} {f : Family}
  {s : Units} {a : Request}

theorem trace {plan : List Step} (seen : ∀ k, Seen w i b k)
    (ok : plan.all (ready a) = true) : Trace w i b a plan := by
  induction plan with
  | nil => exact .done
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    refine .more ?_ ok.1 (ih ok.2)
    cases s with
    | validate => trivial
    | get k => exact seen k

structure Explained (b : Bag) (f : Family) (s : Units) (a : Request) (plan : List Step) : Prop where
  raw : request b = some a
  plan_eq : Options.readOrder .difference f = some plan
  allChecks : plan.all (ready a) = true
  settings : SpanSeries.Selected f a s

theorem explain (ok : read b f = some s) :
    ∃ a plan, Explained b f s a plan := by
  unfold read at ok
  obtain ⟨a,raw,h⟩ := Exact.next ok
  obtain ⟨plan,order,h⟩ := Exact.next h
  obtain ⟨u,good,h⟩ := Exact.next h
  refine ⟨_,_,raw,order,?_,SpanSeries.selected h⟩
  exact GeneratorMeta.guarded good

def ReadOptions (w : World S) (i : ObjectId) (b : Bag) (f : Family) (s : Units) :=
  ∃ a plan, Explained b f s a plan ∧ Trace w i b a plan

theorem read_options (clean : Pristine r fn w)
    (node : w.heap.node i = some (b.object r fn)) (ok : read b f = some s) :
    ReadOptions w i b f s := by
  obtain ⟨a,plan,good⟩ := explain ok
  exact ⟨_,_,good,trace (TemporalPrecision.visible clean node) good.allChecks⟩

end JsProof.Test262.TemporalSpanSeries
