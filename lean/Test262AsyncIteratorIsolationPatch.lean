import Test262AsyncIteratorIsolationSymbols

/-!
Record the actual value to restore. The array iterator prototype is
obtained via a fresh empty array and its original values method.
Installation and restoration both use ordinary [[Set]].
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (World Ready Route Handler getV delivered success start listen check)
open AsyncIteratorCopy.Read (Parts)
open IteratorCells.Id (global expected repeated throwFn)

def Site.location : Site → Nat
  | .symbols .. => global
  | .next => iterProto

def Site.property : Site → Key
  | .symbols .. => symbolKey
  | .next => nextKey

def Site.saved : Site → V
  | .symbols .. => .object control
  | .next => .object IteratorCells.Id.next

def Site.fake : Site → V
  | .symbols .. => .object expected
  | .next => .object throwFn

def probe (h : Memory) : Option Memory := do
  let .object fn ← Indexed.read h source valuesKey | none
  guard (decide (fn = arrayIter))
  let (.normal (.object it),t) := IteratorCells.invoke fn (.object source) [] h | none
  let (.normal (.object parent),z) ←
    Lineage.objectGet IteratorCells.wrappers t (.object it) | none
  guard (decide (parent = iterProto))
  return z

theorem probed {h t} (ok : probe h = some t) :
    Indexed.read h source valuesKey = some (.object arrayIter) ∧
    ∃ it o, IteratorCells.invoke arrayIter (.object source) [] h = (.normal (.object it),t) ∧
      t.node it = some o ∧ o.prototype = some iterProto := by
  obtain ⟨v,get,ok⟩ := unpack ok
  cases v with
  | object fn =>
    obtain ⟨_,same,ok⟩ := unpack ok
    have eq := of_decide_eq_true (guarded same)
    subst fn
    split at ok
    · next it u called =>
      obtain ⟨⟨result,z⟩,read,ok⟩ := unpack ok
      cases result with
      | normal v =>
        cases v with
        | object parent =>
          obtain ⟨_,saved,ok⟩ := unpack ok
          cases ok
          have eq := of_decide_eq_true (guarded saved)
          subst parent
          rw [Lineage.object_agrees] at read
          obtain ⟨o,node,eq⟩ := Lineage.direct_iff.mp read
          cases current : o.prototype with
          | none => rw [current] at eq;cases eq
          | some i =>
            rw [current] at eq
            simp only [Prototypes.encode] at eq
            cases eq
            exact ⟨get,it,o,called,node,current⟩
        | _ => cases ok
      | _ => cases ok
    · cases ok
  | _ => cases ok

def Site.start : Site → Option Memory
  | .symbols x _ => some (realm x)
  | .next => probe (realm [])

def Site.value (site : Site) (h : Memory) := Indexed.read h site.location site.property

def place (site : Site) (h : Memory) (before after : V) : Option Memory := do
  let current ← site.value h
  guard (decide (current = before))
  let (.normal true,t) ← Objects.set IteratorCells.invoke h site.location site.property
    after (.object site.location) h.nodes.length | none
  guard (decide (site.value t = some after))
  return t

theorem placed {site h x y t} (ok : place site h x y = some t) :
    (∀ call, Get call h site.location site.property (.object site.location) h.nodes.length
      (.normal x,h)) ∧
    Set IteratorCells.invoke h site.location site.property y (.object site.location) h.nodes.length
      (.normal true,t) ∧ site.value t = some y := by
  obtain ⟨current,read,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  obtain ⟨⟨result,u⟩,write,ok⟩ := unpack ok
  cases result with
  | normal changed =>
    cases changed with
    | true =>
      obtain ⟨_,bound,ok⟩ := unpack ok
      cases ok
      have before := of_decide_eq_true (guarded eq)
      subst current
      exact ⟨Indexed.get_data read,set_iff.mpr write,of_decide_eq_true (guarded bound)⟩
    | false => cases ok
  | _ => cases ok

def Site.install (site : Site) : Option Memory := do
  let h ← site.start
  place site h site.saved site.fake

def Site.restore (site : Site) (h : Memory) := place site h site.fake site.saved
end JsProof.Test262.AsyncIteratorIsolation
