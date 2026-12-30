import Test262RegExpResultProbe
import ObjectLineage

/-! An ordinary data property named __proto__ and the actual prototype
slot are observed independently. In particular, no inherited legacy
prototype accessor is needed to obtain the own value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpOwnGroups
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open RegExpMatch (Lookup resolve resolved Resolved)

def ownData (h : World) (g : ObjectId) (k : Key) (v : Objects.Value) : Bool :=
  match h.node g with
  | some o => decide (o.own k = some (.fresh v)) && (Lookup.mk g k v).check h
  | none => false

def OwnData (h : World) (g : ObjectId) (k : Key) (v : Objects.Value) :=
  ∃ o, h.node g = some o ∧ o.own k = some (.fresh v) ∧ (Lookup.mk g k v).Read h

theorem seen (ok : ownData h g k v = true) : OwnData h g k v := by
  unfold ownData at ok
  split at ok
  next o got =>
    obtain ⟨own,hit⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨o,got,of_decide_eq_true own,Lookup.read hit⟩
  next => cases ok

def noParent (h : World) (g : ObjectId) : Bool :=
  resolve h RegExpShadow.objectPath &&
    match h.node g with
    | some o => decide (o.prototype = none)
    | none => false

structure NoParent (h : World) (g : ObjectId) : Prop where
  method : Resolved h RegExpShadow.objectPath
  slot : ∃ o, h.node g = some o ∧ o.prototype = none
  result : ∀ r, Lineage.objectGet r h (.object g) = some (.normal (.primitive .null),h)

theorem no_parent (ok : noParent h g = true) : NoParent h g := by
  obtain ⟨method,test⟩ := Bool.and_eq_true_iff.mp ok
  split at test
  next o node =>
    have slot := of_decide_eq_true test
    refine ⟨resolved method,⟨o,node,slot⟩,fun r => ?_⟩
    rw [Lineage.object_agrees]
    apply Lineage.direct_iff.mpr
    exact ⟨o,node,by rw [slot];rfl⟩
  next => cases test

end JsProof.Test262.RegExpOwnGroups
