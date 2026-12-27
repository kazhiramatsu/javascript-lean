import Test262ObjectLiteralRealm
import ObjectDefineOwn
import ObjectPrototype

/-!
Ordinary property definition is an actual partial descriptor update.
The other half of an existing accessor survives. A non-computed prototype
setter only changes [[Prototype]], even if a computed data entry with
the same spelling has already been installed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

inductive Delta where
  | data (v : V)
  | getter (id : ObjectId)
  | setter (id : ObjectId)
  deriving Repr

def Delta.fields : Delta → Objects.Properties.Fields
  | .data v => .full (.fresh v)
  | .getter f => { getter := some (some f), enumerable := some true, configurable := some true }
  | .setter f => { setter := some (some f), enumerable := some true, configurable := some true }

def Delta.effect : Delta → Option Descriptor → Descriptor
  | .data v,_ => .fresh v
  | .getter f,some (.accessor _ g ..) => .accessor (some f) g true true
  | .setter f,some (.accessor g _ ..) => .accessor g (some f) true true
  | .getter f,_ => .accessor (some f) none true true
  | .setter f,_ => .accessor none (some f) true true

theorem Delta.effect_of_allowed {d : Delta} {ext current next}
    (allowed : Objects.Properties.Allowed ext current d.fields next) :
    d.effect current = next := by
  cases current with
  | none =>
    have clear : d.fields.complete = next := allowed.2.2
    cases d <;> exact clear
  | some prior =>
    have update : d.fields.merge prior = next := allowed.2.2
    cases d <;> cases prior <;> exact update

def put (h : Store) (i : ObjectId) (k : Text) (d : Delta) : Option Store := do
  let o ← h.node i
  let n ← Objects.Properties.define o (.string k) d.fields
  return h.setNode i n

def Defined (h : Store) (i : ObjectId) (k : Text) (d : Delta) (t : Store) : Prop :=
  ∃ o n, h.node i = some o ∧ Objects.Properties.Applied o (.string k) d.fields n ∧
    t = h.setNode i n

theorem put_sound {h i k d t} (ok : put h i k d = some t) : Defined h i k d t := by
  rw [put] at ok
  obtain ⟨o,node,ok⟩ := Defaults.splitBind ok
  obtain ⟨n,next,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨o,n,node,Objects.Properties.define_iff.mp next,rfl⟩

theorem Defined.final {h i k d t} (a : Defined h i k d t) :
    t.extra = h.extra ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
    ∃ o n, h.node i = some o ∧ t.node i = some n ∧
      n.own (.string k) = some (d.effect (o.own (.string k))) ∧
      n.prototype = o.prototype ∧ (∀ q, q ≠ .string k → n.own q = o.own q) ∧
      n.creationOrder = if (o.own (.string k)).isSome then o.creationOrder
        else o.creationOrder ++ [.string k] := by
  obtain ⟨o,n,node,step,rfl⟩ := a
  obtain ⟨val,legal,actual⟩ := step.result
  rw [← Delta.effect_of_allowed legal] at actual
  exact ⟨rfl,fun j ne => Heap.node_setNode_other _ ne _,o,n,node,Heap.node_setNode node n,
    actual,step.frame.1,step.frame.2.2,step.ordered⟩

def link (h : Store) (i : ObjectId) (p : Option ObjectId) : Option Store := do
  let (.normal true,t) ← Prototypes.set h i p | none
  return t

def Linked (h : Store) (i : ObjectId) (p : Option ObjectId) (t : Store) : Prop :=
  Prototypes.Modified h i p (.normal true,t)

theorem link_sound {h i p t} (ok : link h i p = some t) : Linked h i p t := by
  rw [link] at ok
  obtain ⟨pair,step,ok⟩ := Defaults.splitBind ok
  split at ok
  · cases ok
    exact Prototypes.set_sound step
  · cases ok

theorem Linked.final {h i p t} (a : Linked h i p t) :
    t.extra = h.extra ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
    ∃ o n, h.node i = some o ∧ t.node i = some n ∧ n.prototype = p ∧
      n.properties = o.properties ∧ n.extensible = o.extensible := by
  unfold Linked at a
  cases a with
  | same node prior =>
    exact ⟨rfl,fun _ _ => rfl,_,_,node,node,prior.symm,rfl,rfl⟩
  | change node _ _ _ =>
    exact ⟨rfl,fun _ => Prototypes.replace_other node p,_,_,node,
      Prototypes.replace_hit node p,rfl,rfl,rfl⟩

def prototype (h : Store) (i : ObjectId) : V → Option Store
  | .primitive .null => link h i none
  | .object id => do
    guard (h.extra.literals.contains id || h.extra.anonymous.contains id)
    link h i (some id)
  | _ => some h

inductive Prototype (h : Store) (i : ObjectId) : V → Store → Prop where
  | object : Linked h i (some j) t → Prototype h i (.object j) t
  | null : Linked h i none t → Prototype h i (.primitive .null) t
  | ignored : v ≠ .null → Prototype h i (.primitive v) h
  | symbol : Prototype h i (.symbol n) h

theorem prototype_sound {h i v t} (ok : prototype h i v = some t) : Prototype h i v t := by
  cases v with
  | object j =>
    rw [prototype] at ok
    obtain ⟨_,_,step⟩ := Defaults.splitBind ok
    exact .object (link_sound step)
  | symbol n => cases ok; exact .symbol
  | primitive v =>
    cases v
    case null => exact .null (link_sound ok)
    all_goals cases ok; exact .ignored (by intro bad; cases bad)
end JsProof.Test262.ObjectLiteral
