import Test262IteratorFromDispatch

/-!
Array.from iterates the actual returned object. Inherited identity
and the data property for next are read before entering the common
array collector with calls extended to include the wrapper methods.
Iterator.prototype.toArray instead uses a direct iterator record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

def onResult (env : Env) (w : Handle) : Hooks Cell :=
  ⟨fun id self args h =>
      if id = nextFn then completed h (method env w self .next args h)
      else if id = returnFn then completed h (method env w self .leave args h)
      else call env id self args h,
    fun h id => id == nextFn || id == returnFn || callable env h id⟩

theorem wrapped_step {env w self args h}
    (safe : (data ((onResult env w).call nextFn self args h).2).invalid = false) :
    Iteration.From.Applied (hooks env) root h (slot w self) .next
      ((onResult env w).call nextFn self args h) :=
  Iteration.From.apply_iff.mp (complete_ok (h := h) (opt := method env w self .next args h) safe)

def arrayFrom (env : Env) (h : Memory) (w : Handle) : Option (ObjectId × Memory) := do
  let fn ← IteratorStream.methodId ordinary h w.id
  let (id,t) := h.allocate IteratorStream.fresh
  let (r,u) ← IteratorStream.iterated ordinary t w.id fn
  let z ← Iteration.Collect.fill (onResult env w) r id 24 u 0
  guard (!(data z).invalid)
  return (id,z)

def BuiltArray (env : Env) (h : Memory) (w : Handle) (id : ObjectId) (z : Memory) :=
  ∃ fn t r u n, IteratorStream.methodId ordinary h w.id = some fn ∧ h.allocate IteratorStream.fresh = (id,t) ∧
    IteratorStream.iterated ordinary t w.id fn = some (r,u) ∧ n ≤ 24 ∧
    Iteration.Collect.Fills (onResult env w) r id u 0 n z ∧ (data z).invalid = false

theorem arrayFrom_iff {env h w id z} :
    arrayFrom env h w = some (id,z) ↔ BuiltArray env h w id z := by
  constructor
  · intro ok
    obtain ⟨fn,hit,rest⟩ := unpack ok
    obtain ⟨⟨r,u⟩,ready,rest⟩ := unpack rest
    obtain ⟨t,filled,rest⟩ := unpack rest
    obtain ⟨_,valid,eq⟩ := unpack rest
    obtain ⟨n,le,ran⟩ := Iteration.Collect.fill_iff.mp filled
    cases eq
    exact ⟨_,_,_,_,_,hit,rfl,ready,le,ran,IteratorTrace.false_of_guard valid⟩
  · rintro ⟨fn,t,r,u,n,hit,made,ready,le,ran,valid⟩
    cases made
    have g : (guard (!(data z).invalid) : Option Unit) = some () := by rw [valid];rfl
    exact repack hit (repack ready (repack (ran.run le) (repack g rfl)))


def compare (env : Env) (h : Memory) (w : Handle) (expected : List Datum) :
    Option Memory := do
  let (i,z) ← arrayFrom env h w
  guard (decide (IteratorStream.readArray z i = some (expected.map Value.primitive)))
  return z

theorem compared {env h w xs z} (ok : compare env h w xs = some z) :
    ∃ id, BuiltArray env h w id z ∧
      IteratorStream.readArray z id = some (xs.map Value.primitive) := by
  obtain ⟨⟨i,t⟩,made,rest⟩ := unpack ok
  obtain ⟨_,same,eq⟩ := unpack rest
  cases eq
  exact ⟨i,arrayFrom_iff.mp made,of_decide_eq_true (guarded same)⟩

def toArray (env : Env) (h : Memory) (w : Handle) : Option Memory := do
  let m := Method.toArray
  guard (decide (staticRead h w.id (key m.label) = some (.object m.id)))
  let ops := onResult env w
  let (.normal record,t) ← Iteration.direct ops h w.id | none
  let (.normal (.items xs),z) ← Iteration.Eager.drive ops record t ⟨.collect [],0⟩ 24 | none
  guard (!(data z).invalid)
  let (.normal (.object _),u) := IteratorTrace.array z (xs.map some) | none
  return u

theorem collected {env h w u} (ok : toArray env h w = some u) :
    ∃ record t n xs z id,
      Iteration.Captured (onResult env w) h w.id (.normal record,t) ∧
      n ≤ 24 ∧ Iteration.Eager.Reaches (onResult env w) record t ⟨.collect [],0⟩ n
        (.normal (.items xs),z) ∧ IteratorTrace.array z (xs.map some) = (.normal (.object id),u) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨exit,t⟩,read,rest⟩ := unpack rest
  cases exit with
  | normal record =>
    obtain ⟨⟨status,z⟩,ran,rest⟩ := unpack rest
    cases status with
    | normal res =>
      cases res with
      | items xs =>
        obtain ⟨_,_,tail⟩ := unpack rest
        obtain ⟨n,small,steps⟩ := Iteration.Eager.drive_iff.mp ran
        generalize made : IteratorTrace.array z (xs.map some) = created at tail
        obtain ⟨answer,v⟩ := created
        cases answer with
        | normal value =>
          cases value with
          | object id =>
            cases tail
            exact ⟨record,t,n,xs,z,id,Iteration.direct_iff.mp read,small,steps,made⟩
          | _ => cases tail
        | _ => cases tail
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorFrom
