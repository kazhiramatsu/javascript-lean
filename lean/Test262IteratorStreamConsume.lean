import Test262IteratorStreamChain
import ObjectIteratorCollect

/-!
Resolve the iterator method first. The result array is allocated before
calling that method and opening the returned iterator. An empty for-of
body still reads the value of each step in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

def methodId (env : Env) (h : Memory) (i : ObjectId) : Option ObjectId := do
  let .object fn ← staticRead h i iteratorKey | none
  guard (callable env h fn)
  return fn

theorem acquired {env h i fn} (ok : methodId env h i = some fn) :
    Get (call env) h i iteratorKey (.object i) h.nodes.length (.normal (.object fn),h) ∧
      callable env h fn = true := by
  obtain ⟨v,got,rest⟩ := unpack ok
  cases v with
  | object k =>
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    exact ⟨IteratorPlan.static_get got _,guarded yes⟩
  | _ => cases rest

def iterated (env : Env) (h : Memory) (i fn : ObjectId) : Option (Record × Memory) := do
  let (.normal (.object it),t) := call env fn (.object i) [] h | none
  let (.normal r,z) ← Iteration.direct (ops env) t it | none
  return (r,z)

theorem opened {env h i fn r z} (ok : iterated env h i fn = some (r,z)) :
    ∃ it t, call env fn (.object i) [] h = (.normal (.object it),t) ∧
      Iteration.Captured (ops env) t it (.normal r,z) := by
  unfold iterated at ok
  generalize e : call env fn (.object i) [] h = reply at ok
  obtain ⟨exit,t⟩ := reply
  cases exit with
  | normal v =>
    cases v with
    | object it =>
      obtain ⟨⟨result,z⟩,got,eq⟩ := unpack ok
      cases result with
      | normal =>
        cases eq
        exact ⟨_,_,rfl,Iteration.direct_iff.mp got⟩
      | _ => cases eq
    | _ => cases ok
  | _ => cases ok

def fresh := Arrays.build (some arrayProto) 0 []

def arrayFrom (env : Env) (h : Memory) (i : ObjectId) : Option (ObjectId × Memory) := do
  let fn ← methodId env h i
  let (id,t) := h.allocate fresh
  let (r,u) ← iterated env t i fn
  let z ← Iteration.Collect.fill (ops env) r id 24 u 0
  guard (!(data z).invalid)
  return (id,z)

def From (env : Env) (h : Memory) (i id : ObjectId) (z : Memory) :=
  ∃ fn t r u n, methodId env h i = some fn ∧ h.allocate fresh = (id,t) ∧
    iterated env t i fn = some (r,u) ∧ n ≤ 24 ∧
    Iteration.Collect.Fills (ops env) r id u 0 n z ∧ (data z).invalid = false

theorem arrayFrom_iff {env h i id z} :
    arrayFrom env h i = some (id,z) ↔ From env h i id z := by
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

def drained (env : Env) (h : Memory) (i : ObjectId) : Option Memory := do
  let fn ← methodId env h i
  let (r,t) ← iterated env h i fn
  let (.normal (.items _),z) ← Iteration.Eager.drive (ops env) r t ⟨.collect [],0⟩ 24 | none
  guard (!(data z).invalid)
  return z

theorem drained_sound {env h i z} (ok : drained env h i = some z) :
    ∃ fn r t n xs, methodId env h i = some fn ∧ iterated env h i fn = some (r,t) ∧
      n ≤ 24 ∧ Iteration.Eager.Reaches (ops env) r t ⟨.collect [],0⟩ n (.normal (.items xs),z) ∧
      (data z).invalid = false := by
  obtain ⟨fn,hit,rest⟩ := unpack ok
  obtain ⟨⟨r,t⟩,opened,rest⟩ := unpack rest
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal result =>
    cases result with
    | items xs =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      obtain ⟨n,le,reached⟩ := Iteration.Eager.drive_iff.mp ran
      exact ⟨fn,r,t,n,xs,hit,opened,le,reached,IteratorTrace.false_of_guard valid⟩
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorStream
