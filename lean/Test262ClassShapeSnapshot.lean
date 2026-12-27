import Test262ClassShapeReference

/-!
Object.getOwnPropertyDescriptor is materialized as a fresh ordinary
object. Reading its get and set fields never runs the inspected code.
Function own properties are tested without traversing Function.prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

def snapshot (h : World) (id : ObjectId) : Option (ObjectId × World) := do
  let (.normal (.object i),t) ← IntrinsicOwn.getOwnDescriptor h id
    ObjectBox.Brand.ordinary.prototype (key "accessor") | none
  return (i,t)

def Snapshot (h : World) (id i : ObjectId) (t : World) :=
  ∃ o d, h.node id = some o ∧ o.own (key "accessor") = some d ∧
    IntrinsicOwn.getOwnDescriptor h id ObjectBox.Brand.ordinary.prototype (key "accessor") =
      some (.normal (.object i),t) ∧
    IntrinsicOwn.Fresh h t ObjectBox.Brand.ordinary.prototype i d

def Scope.inspect (s : Scope) (h : World) (name : String) : Option World := do
  guard (s.owns h name)
  let (obj,t) ← s.receiver h .fresh
  let (proto,u) ← s.receiver (put t "instance" (.object obj)) .proto
  let (id,w) ← snapshot u proto
  return put w "accessor" (.object id)

def Inspected (s : Scope) (h : World) (name : String) (z : World) :=
  s.owns h name = true ∧
  ∃ obj t proto u id w, Received s h .fresh obj t ∧
    Received s (put t "instance" (.object obj)) .proto proto u ∧
    Snapshot u proto id w ∧ z = put w "accessor" (.object id)

def Selection.slot : Selection → String
  | .method => "instance"
  | .getter | .setter => "accessor"

def Selection.name : Selection → String
  | .method => "method"
  | .getter => "get"
  | .setter => "set"

def Scope.inspectOwn (s : Scope) (h : World) (target : Selection) (k : RestrictedKey)
    (present : Bool) : Option World := do
  let owner ← ClassDefault.objectId h target.slot
  let (.object fn,t) ← s.read h owner (key target.name) | none
  let _ ← s.find fn
  let obj ← t.node fn
  guard (decide ((obj.own (key k.text)).isSome = present))
  return t

def InspectedOwn (s : Scope) (h : World) (target : Selection) (k : RestrictedKey)
    (present : Bool) (t : World) :=
  ∃ owner fn reg, ClassDefault.objectId h target.slot = some owner ∧
    Access s h owner (key target.name) (.object fn) t ∧ s.find fn = some reg ∧
    IntrinsicOwn.Present t fn (key k.text) present

variable {s : Scope} {h t : World} {id i : ObjectId} {name : String}
  {target : Selection} {k : RestrictedKey} {b : Bool}

theorem snapshot_iff : snapshot h id = some (i,t) ↔ Snapshot h id i t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,read,done⟩ := unpack ok
    cases tag with
    | normal obj =>
      cases obj <;> cases done
      cases node : h.node id with
      | none => unfold IntrinsicOwn.getOwnDescriptor at read;rw [node] at read;cases read
      | some o =>
        cases own : o.own (key "accessor") with
        | none =>
          rw [IntrinsicOwn.missing node own] at read
          cases read
        | some d =>
          obtain ⟨_,_,result,fresh⟩ := IntrinsicOwn.returned node own
            ObjectBox.Brand.ordinary.prototype
          rw [read] at result
          cases result
          exact ⟨_,_,node,own,read,fresh⟩
    | _ => cases done
  · rintro ⟨_,_,_,_,read,_⟩
    exact repack read rfl

theorem inspect_iff : s.inspect h name = some t ↔ Inspected s h name t := by
  constructor
  · intro ok
    obtain ⟨_,name,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,proto,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,snap,done⟩ := unpack ok
    cases done
    exact ⟨guarded name,_,_,_,_,_,_,receiver_iff.mp made,receiver_iff.mp proto,
      snapshot_iff.mp snap,rfl⟩
  · rintro ⟨name,_,_,_,_,_,_,made,proto,snap,rfl⟩
    unfold Scope.inspect
    exact repack (by rw [name];rfl) (repack (receiver_iff.mpr made)
      (repack (receiver_iff.mpr proto) (repack (snapshot_iff.mpr snap) rfl)))

theorem inspect_own_iff : s.inspectOwn h target k b = some t ↔ InspectedOwn s h target k b t := by
  constructor
  · intro ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    obtain ⟨⟨v,_⟩,read,ok⟩ := unpack ok
    cases v <;> try cases ok
    obtain ⟨_,fn,ok⟩ := unpack ok
    obtain ⟨_,obj,ok⟩ := unpack ok
    obtain ⟨_,valid,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,slot,read_iff.mp read,fn,_,obj,of_decide_eq_true (guarded valid)⟩
  · rintro ⟨_,_,_,slot,access,fn,_,obj,valid⟩
    refine repack slot (repack (read_iff.mpr access) (repack fn (repack obj ?_)))
    exact repack (by rw [decide_eq_true valid];rfl) rfl

/-- Agreement of the heap projection with the existing strict-method
profile. Neither name is an own slot even if its inherited accessor throws. -/
theorem restricted (tag : ClassStatic.Kind) (world : World)
    (m : Classes.Restricted.Method) (field : RestrictedKey) :
    let pair := tag.allocate world
    IntrinsicOwn.Present pair.2 pair.1 (key field.text) (m.own field) := by
  rw [m.not_own]
  cases tag <;> cases field <;> exact ⟨_,Heap.node_allocate _ _,rfl⟩
end JsProof.Test262.ClassShape
