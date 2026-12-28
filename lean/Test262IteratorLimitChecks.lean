import Test262IteratorLimitEffects

/-!
Consume one suspended drop, possibly wrapping an earlier drop helper.
The second request layer uses the original receiver and the first
helper's own suspended frame. Array.from consumes a single take.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorInner (remember privateKey)
open IteratorBox.Driver (core driver)

def check (a : Actions) (h : Memory) (i : ObjectId) (value done : Datum) : Option Memory := do
  guard (decide (staticRead h i nextKey = some (.object IteratorTrace.nextFn)))
  let (.normal (.object j),z) ← IteratorTrace.dispatch (driver a) h i .next | none
  guard (!(data z).invalid)
  guard (decide (staticRead z j valueKey = some (.primitive value)))
  guard (decide (staticRead z j doneKey = some (.primitive done)))
  return z

theorem observed {a h i value done z} (ok : check a h i value done = some z) :
    (∀ call, Get call h i nextKey (.object i) h.nodes.length (.normal (.object IteratorTrace.nextFn),h)) ∧
    ∃ j, IteratorTrace.Dispatched (driver a) h i .next (.normal (.object j),z) ∧
      (data z).invalid = false ∧
      staticRead z j valueKey = some (.primitive value) ∧
      staticRead z j doneKey = some (.primitive done) := by
  obtain ⟨_,read,rest⟩ := unpack ok
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,valid,rest⟩ := unpack rest
      obtain ⟨_,got,rest⟩ := unpack rest
      obtain ⟨_,last,eq⟩ := unpack rest
      cases eq
      exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded read)),_,
        IteratorTrace.dispatch_iff.mp ran,IteratorTrace.false_of_guard valid,
        of_decide_eq_true (guarded got),of_decide_eq_true (guarded last)⟩
    | _ => cases rest
  | _ => cases rest

def blocks (src : Source) (h : Memory) (d : Drop) : Option Memory := do
  let (.object i,t) ← IteratorStream.instantiate h src | none
  let (j,u) ← start false inherited t i d.first
  let (k,v) ← match d.second with
    | none => some (j,u)
    | some n => start false inherited u j n
  check inherited v k d.value d.done

def arrays (src : Source) (h : Memory) (obs : Count × List Datum) : Option Memory := do
  let (.object i,t) ← IteratorStream.instantiate h src | none
  let (j,u) ← start true inherited t i obs.1
  IteratorBox.Driver.compare inherited u j (.object j) (obs.2.map Value.primitive)

theorem collected {src h obs z} (ok : arrays src h obs = some z) :
    ∃ i t j u, IteratorStream.instantiate h src = some (.object i,t) ∧
      start true inherited t i obs.1 = some (j,u) ∧
      ∃ fn b id w r y n,
        IteratorBox.Driver.method inherited u j (.object j) = some (fn,b) ∧
        b.allocate IteratorStream.fresh = (id,w) ∧
        IteratorBox.Driver.openRecord inherited w (.object j) fn = some (r,y) ∧ n ≤ 24 ∧
        Iteration.Collect.Fills (driver inherited) r id y 0 n z ∧ (data z).invalid = false ∧
        IteratorStream.readArray z id = some (obs.2.map Value.primitive) := by
  obtain ⟨⟨v,t⟩,fresh,rest⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨⟨j,u⟩,ran,rest⟩ := unpack rest
    exact ⟨_,_,_,_,fresh,ran,IteratorBox.Driver.compared rest⟩
  | _ => cases rest

def log (h : Memory) : Option (List V) := do
  let .object i ← localValue h "valueGets" | none
  IteratorStream.readArray h i

def recorded (h : Memory) : Option (List Datum) → Option Unit
  | none => some ()
  | some xs => guard (decide (log h = some (xs.map Value.primitive)))

def trial (cls fn : ObjectId) (n : Number) (h : Memory) (w : Watch) : Option Memory := do
  let (i,t) ← instantiate h cls n w.length
  let (j,u) ← start false (effects fn) t i (.plain w.limit)
  recorded u w.before
  let z ← check (effects fn) u j w.value w.done
  guard (decide (log z = some (w.after.map Value.primitive)))
  return z

def Trial (cls fn : ObjectId) (n : Number) (h : Memory) (w : Watch) (z : Memory) :=
  ∃ i t j u, instantiate h cls n w.length = some (i,t) ∧
    start false (effects fn) t i (.plain w.limit) = some (j,u) ∧
    recorded u w.before = some () ∧ check (effects fn) u j w.value w.done = some z ∧
    log z = some (w.after.map Value.primitive)

theorem trial_iff {cls fn n h w z} : trial cls fn n h w = some z ↔ Trial cls fn n h w z := by
  constructor
  · intro ok
    obtain ⟨⟨i,t⟩,made,rest⟩ := unpack ok
    obtain ⟨⟨j,u⟩,began,rest⟩ := unpack rest
    obtain ⟨⟨⟩,prior,rest⟩ := unpack rest
    obtain ⟨v,ran,rest⟩ := unpack rest
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    exact ⟨_,_,_,_,made,began,prior,ran,of_decide_eq_true (guarded yes)⟩
  · rintro ⟨_,_,_,_,made,began,prior,ran,last⟩
    refine repack made (repack began (repack prior (repack ran ?_)))
    rw [decide_eq_true last]
    rfl
end JsProof.Test262.IteratorLimit
