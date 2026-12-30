import Test262PromiseDictionaryLedgerSlots
import ObjectKeys

/-!
CreateKeyedPromiseCombinatorResultObject, October 27 2026 draft. Reject duplicate keys outside the [[OwnPropertyKeys]] contract. The result uses a null prototype; individual settlement records use the realm's Object.prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryLedger
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

def build : Slots → Object → Option Object
  | [],o => some o
  | ⟨_,none⟩::_,_ => none
  | ⟨k,some v⟩::xs,o =>
    match o.own k with
    | none => build xs (o.put k (.fresh v))
    | some _ => none

structure Built (xs : Slots) (o t : Object) : Prop where
  proto : t.prototype = o.prototype
  extensible : t.extensible = o.extensible
  order : t.creationOrder = o.creationOrder ++ xs.map Entry.name
  unchanged : ∀ {k d}, o.own k = some d → t.own k = some d
  descriptors : ∀ {k v}, (⟨k,some v⟩ : Entry) ∈ xs → t.own k = some (.fresh v)
  filled : holes xs = 0

theorem built {xs : Slots} {o t : Object} (ok : build xs o = some t) : Built xs o t := by
  induction xs generalizing o with
  | nil =>
    cases ok
    exact ⟨rfl,rfl,(List.append_nil _).symm,id,(fun found => nomatch found),rfl⟩
  | cons x xs ih =>
    obtain ⟨k,value⟩ := x
    cases value with
    | none => cases ok
    | some v =>
      cases fresh : o.own k with
      | some _ => rw [build,fresh] at ok; cases ok
      | none =>
        rw [build,fresh] at ok
        have sub := ih ok
        refine ⟨sub.proto,sub.extensible,?_,?_,?_,sub.filled⟩
        · rw [sub.order,Object.creationOrder_put,fresh]
          change (o.creationOrder ++ [k]) ++ xs.map Entry.name = _
          rw [List.append_assoc]
          rfl
        · intro name d old
          have ne : name ≠ k := by
            intro eq
            subst name
            rw [fresh] at old
            cases old
          apply sub.unchanged
          rw [Object.own_put_other _ ne]
          exact old
        · intro name data hit
          cases hit with
          | head => exact sub.unchanged (o.own_put k _)
          | tail _ tail => exact sub.descriptors tail

def dictionary (xs : Slots) := build xs {}

theorem layout {xs : Slots} {o : Object} (ok : dictionary xs = some o) :
    o.prototype = none ∧ o.extensible = true ∧ o.creationOrder = xs.map Entry.name ∧
    ∀ {k v}, (⟨k,some v⟩ : Entry) ∈ xs → o.own k = some (.data v true true true) :=
  let made := built ok
  ⟨made.proto,made.extensible,made.order,made.descriptors⟩

def wrapper (reject : Bool) (v : V) : Object :=
  let base : Object := {prototype:=some GeneratorMeta.objectProto}
  let status := str (if reject then "rejected" else "fulfilled")
  let name := if reject then "reason" else "value"
  (base.put (key "status") (.fresh status)).put (key name) (.fresh v)

theorem wrapper_layout (b : Bool) (v : V) :
    let o := wrapper b v
    o.prototype = some GeneratorMeta.objectProto ∧
    o.creationOrder = [key "status",key (if b then "reason" else "value")] ∧
    o.own (key "status") = some (.fresh (str (if b then "rejected" else "fulfilled"))) ∧
    o.own (key (if b then "reason" else "value")) = some (.fresh v) ∧
    o.own (key (if b then "value" else "reason")) = none := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def materialize (h : Store) (op : Variant) (reject : Bool) (v : V) : V × Store :=
  match op with
  | .all => (v,h)
  | .settled =>
    let (id,t) := h.allocate (wrapper reject v)
    (.object id,t)

theorem settled_fresh (h : Store) (b : Bool) (v : V) :
    ∃ id t, materialize h .settled b v = (.object id,t) ∧
      h.node id = none ∧ t.node id = some (wrapper b v) :=
  ⟨_,_,rfl,h.allocate_fresh (wrapper b v),h.node_allocate (wrapper b v)⟩
end JsProof.Test262.PromiseDictionaryLedger
