import Test262ProxyEnumerateValues

/-!
A boundary proof, not an engine-independent success claim. The helper
observes the order of enumerable keys. Swapping the first two distinct
keys preserves the permutation requirement and changes the assertion.
The value traversals do not depend on that choice of enumeration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEnumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward
open ProxyUpdate (StoreM Memory)
open ProxyQuery (privateKey)
open Objects.Iteration

def replay (p : Program) (h : StoreM) (order : List Key) :=
  decide (order = p.names) && values p h

def disagree : List Key → Bool
  | x::y::_ => decide (x ≠ y)
  | _ => false

theorem alternative {keys : List Key} (ok : disagree keys = true) :
    ∃ other, other.Perm keys ∧ other ≠ keys := by
  cases keys with
  | nil => cases ok
  | cons x xs =>
    cases xs with
    | nil => cases ok
    | cons y ys =>
      refine ⟨y::x::ys,.swap x y ys,?_⟩
      intro same
      exact (of_decide_eq_true ok) (List.cons.inj same).1.symm

def verify (p : Program) : Bool :=
  let h := realm p.elements
  present h && methods.all (fun name => passed name h) &&
  match enumerate h with
  | none => false
  | some (ks,t) => disagree ks && replay p t ks

def Boundary (p : Program) :=
  let h := realm p.elements
  Hook h ∧ (∀ name ∈ methods, passed name h = true) ∧
  ∃ ks t, Enumerated h ks t ∧ ks = p.names ∧ ValuesObserved p t ∧
    replay p t ks = true ∧
    (∀ order, replay p t order = true ↔ order = ks) ∧
    (∃ other, other.Perm ks ∧ replay p t other = false)

theorem boundary {p} (ok : verify p = true) : Boundary p := by
  unfold verify at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨has_legacy ok.1.1,ok.1.2,?_⟩
  have checked := ok.2
  split at checked
  · contradiction
  next ks t got =>
    rw [Bool.and_eq_true] at checked
    obtain ⟨other,perm,diff⟩ := alternative checked.1
    have yes := checked.2
    rw [replay,Bool.and_eq_true] at yes
    have names := of_decide_eq_true yes.1
    have iff (order : List Key) : replay p t order = true ↔ order = ks := by
      rw [replay,Bool.and_eq_true,decide_eq_true_eq,yes.2,← names]
      exact ⟨And.left,fun e => ⟨e,rfl⟩⟩
    exact ⟨ks,t,enumerated got,names,traversed yes.2,checked.2,iff,
      other,perm,Bool.eq_false_iff.mpr fun run => diff ((iff other).mp run)⟩

end JsProof.Test262.ProxyEnumerate
