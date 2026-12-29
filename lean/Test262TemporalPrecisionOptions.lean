import Test262TemporalPrecisionBag

/-!
Run the method's option plan against the concrete argument. Text and
numeric options have separate conversion paths. Group validation follows
the four Gets and does not read the properties a second time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)

open Objects.Temporal.Options (Step)

def numeric : V → Option (Option Number)
  | .primitive (.number n) => some (some n)
  | .primitive .undef => some none
  | _ => none

def text : V → Option (Option Text)
  | .primitive (.text x) => some (some x)
  | .primitive .undef => some none
  | _ => none

def Bag.fields (b : Bag) : Option Fields := do
  guard (b.lookup .largestUnit = .undef)
  let amount ← numeric (b.lookup .roundingIncrement)
  let rounding ← text (b.lookup .roundingMode)
  let smallest ← text (b.lookup .smallestUnit)
  return ⟨smallest,amount,rounding⟩

def optionText (a : Fields) : Options.Lookup
  | .roundingMode => a.rounding
  | .smallestUnit => a.smallest
  | _ => none

def ready (a : Fields) (s : Step) : Bool :=
  match s with
  | .get .roundingIncrement => (Increment.read a.amount).isSome
  | _ => decide (s.check .difference (optionText a) = .next)

def Bag.settings (b : Bag) (f : Family) : Option Settings := do
  let a ← b.fields
  let plan ← Options.readOrder .difference f
  guard (plan.all (ready a))
  a.check f

def Inspect (w : World S) (i : ObjectId) (b : Bag) : Step → Prop
  | .get k => Seen w i b k
  | .validate .. => True

inductive Trace (w : World S) (i : ObjectId) (b : Bag) (a : Fields) : List Step → Prop where
  | done : Trace w i b a []
  | more : Inspect w i b s → ready a s = true → Trace w i b a tail → Trace w i b a (s::tail)

variable {S : Type} {r : Realm} {w : World S} {fn i : ObjectId} {b : Bag} {f : Family}
  {s : Settings} {a : Fields}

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

structure Explained (b : Bag) (f : Family) (s : Settings) (a : Fields) (plan : List Step) : Prop where
  raw : b.fields = some a
  plan_eq : Options.readOrder .difference f = some plan
  allChecks : plan.all (ready a) = true
  settings : Precision.Accepted a f s

theorem explain (ok : b.settings f = some s) :
    ∃ a plan, Explained b f s a plan := by
  unfold Bag.settings at ok
  obtain ⟨a,raw,h⟩ := Exact.next ok
  obtain ⟨plan,order,h⟩ := Exact.next h
  obtain ⟨u,good,h⟩ := Exact.next h
  refine ⟨_,_,raw,order,?_,Precision.accepted h⟩
  exact GeneratorMeta.guarded good

def ReadOptions (w : World S) (i : ObjectId) (b : Bag) (f : Family) (s : Settings) :=
  ∃ a plan, Explained b f s a plan ∧ Trace w i b a plan

theorem read_options (clean : Pristine r fn w)
    (node : w.heap.node i = some (b.object r fn)) (ok : b.settings f = some s) :
    ReadOptions w i b f s := by
  obtain ⟨a,plan,good⟩ := explain ok
  exact ⟨_,_,good,trace (visible clean node) good.allChecks⟩

theorem settings_bound (ok : b.settings f = some s) :
    1 ≤ s.increment ∧ s.increment ≤ 1000000000 := by
  obtain ⟨a,plan,h⟩ := explain ok
  exact ⟨h.settings.lower,h.settings.upper⟩

end JsProof.Test262.TemporalPrecision
