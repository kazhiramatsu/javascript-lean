import Test262IteratorBoxDriver

/-!
Array.from and an empty for-of loop share iterator method capture
and step semantics. Separate the lookup object and the Call receiver
for GetV of a primitive. Array.from allocates its result after the
method has been fetched and before that method is invoked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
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

namespace Driver

def method (a : Actions) (h : Memory) (base : ObjectId) (self : V) : Option (ObjectId × Memory) := do
  let (.normal (.object fn),t) ← get (driver a).call h base iteratorKey self h.nodes.length | none
  guard ((driver a).callable t fn)
  return (fn,t)

theorem selected {a h base self fn t} (ok : method a h base self = some (fn,t)) :
    Get (driver a).call h base iteratorKey self h.nodes.length (.normal (.object fn),t) ∧
    (driver a).callable t fn = true := by
  obtain ⟨⟨exit,u⟩,got,rest⟩ := unpack ok
  cases exit with
  | normal v =>
    cases v with
    | object id =>
      obtain ⟨_,yes,eq⟩ := unpack rest
      cases eq
      exact ⟨get_iff.mpr got,guarded yes⟩
    | _ => cases rest
  | _ => cases rest

def openRecord (a : Actions) (h : Memory) (self : V) (fn : ObjectId) : Option (Record × Memory) := do
  let (.normal (.object id),t) := (driver a).call fn self [] h | none
  let (.normal r,u) ← Iteration.direct (driver a) t id | none
  return (r,u)

theorem opened {a h self fn r u} (ok : openRecord a h self fn = some (r,u)) :
    ∃ id t, (driver a).call fn self [] h = (.normal (.object id),t) ∧
      Iteration.Captured (driver a) t id (.normal r,u) := by
  unfold openRecord at ok
  generalize hit : (driver a).call fn self [] h = result at ok
  obtain ⟨exit,t⟩ := result
  cases exit with
  | normal v =>
    cases v with
    | object id =>
      obtain ⟨⟨done,z⟩,found,eq⟩ := unpack ok
      cases done with
      | normal =>
        cases eq
        exact ⟨_,_,rfl,Iteration.direct_iff.mp found⟩
      | _ => cases eq
    | _ => cases ok
  | _ => cases ok

def compare (a : Actions) (h : Memory) (base : ObjectId) (self : V)
    (xs : List V) : Option Memory := do
  let (fn,t) ← method a h base self
  let (id,u) := t.allocate IteratorStream.fresh
  let (r,b) ← openRecord a u self fn
  let z ← Iteration.Collect.fill (driver a) r id 24 b 0
  guard (!(data z).invalid)
  guard (decide (IteratorStream.readArray z id = some xs))
  return z

theorem compared {a h base self xs z} (ok : compare a h base self xs = some z) :
    ∃ fn t id u r b n,
      method a h base self = some (fn,t) ∧ t.allocate IteratorStream.fresh = (id,u) ∧
      openRecord a u self fn = some (r,b) ∧ n ≤ 24 ∧
      Iteration.Collect.Fills (driver a) r id b 0 n z ∧ (data z).invalid = false ∧
      IteratorStream.readArray z id = some xs := by
  obtain ⟨⟨fn,t⟩,hit,rest⟩ := unpack ok
  obtain ⟨⟨r,b⟩,opened,rest⟩ := unpack rest
  obtain ⟨u,filled,rest⟩ := unpack rest
  obtain ⟨_,safe,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  obtain ⟨n,le,steps⟩ := Iteration.Collect.fill_iff.mp filled
  exact ⟨_,_,_,_,_,_,_,hit,rfl,opened,le,steps,IteratorTrace.false_of_guard safe,
    of_decide_eq_true (guarded yes)⟩

def rejects (a : Actions) (h : Memory) (i : ObjectId) : Option Memory := do
  let (fn,t) ← method a h i (.object i)
  let (r,u) ← openRecord a t (.object i) fn
  let (.typeError,z) ← Iteration.Eager.drive (driver a) r u ⟨.collect [],0⟩ 24 | none
  guard (!(data z).invalid)
  return z

theorem rejected {a h i z} (ok : rejects a h i = some z) :
    ∃ fn t r u n, method a h i (.object i) = some (fn,t) ∧
      openRecord a t (.object i) fn = some (r,u) ∧ n ≤ 24 ∧
      Iteration.Eager.Reaches (driver a) r u ⟨.collect [],0⟩ n (.typeError,z) ∧
      (data z).invalid = false := by
  obtain ⟨⟨fn,t⟩,hit,rest⟩ := unpack ok
  obtain ⟨⟨r,u⟩,opened,rest⟩ := unpack rest
  obtain ⟨⟨exit,v⟩,ran,rest⟩ := unpack rest
  cases exit with
  | typeError =>
    obtain ⟨_,safe,eq⟩ := unpack rest
    cases eq
    obtain ⟨n,le,steps⟩ := Iteration.Eager.drive_iff.mp ran
    exact ⟨_,_,_,_,_,hit,opened,le,steps,IteratorTrace.false_of_guard safe⟩
  | _ => cases rest

end Driver
end JsProof.Test262.IteratorBox
