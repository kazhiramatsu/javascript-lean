import ObjectClassDefine
import Test262ClassDefault

/-!
Class creation with an arbitrary ordinary prototype parent, including
null. The constructor's own prototype and the prototype's constructor
use different descriptors. Only the latter uses DefineMethodProperty.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)

def proto (parent : Parent) : Object := {prototype := parent.proto}

def fn (parent : Parent) (name : String) (id : ObjectId) : Object :=
  let o := {(ObjectBox.functionObject 0) with prototype := some parent.ctor}
  let o := o.put (key "name") (.data (str name) false false true)
  o.put (key "prototype") (.data (.object id) false false false)

def seed (h : World) (name : String) (parent : Parent) : Layout × World :=
  let (id,t) := h.allocate (proto parent)
  let (ctor,w) := t.allocate (fn parent name id)
  (⟨ctor,id⟩,w)

def define (h : World) (id : ObjectId) (k : Key) (d : Descriptor) : Option World := do
  let (.normal (.object result),t) ← ClassDefinition.install h id k d | none
  guard (decide (id = result))
  return t

def build (h : World) (name : String) (parent : Parent) : Option (Layout × World) := do
  let (cls,u) := seed h name parent
  return (cls,← define u cls.prototype (key "constructor") (method cls.ctor))

def ordinary (constructor : ObjectId → Bool) (call : Objects.Calls State) : Heritage State where
  functionPrototype := ObjectBox.Brand.function.prototype
  constructor := constructor
  read h fn := get call h fn (key "prototype") (.object fn) h.nodes.length

def base (id : ObjectId) := ordinary (fun i => i == id) plain.calls

def extendsParent (h : World) (id : ObjectId) : Option (Parent × World) := do
  let (.normal p,t) ← ClassDefinition.select (base id) h (.object id) | none
  return (p,t)

variable {h t w : World} {id : ObjectId} {k : Key} {d : Descriptor}
  {name : String} {parent : Parent} {cls : Layout}

theorem define_iff : define h id k d = some t ↔ Defined h id k d t := by
  constructor
  · intro ok
    obtain ⟨⟨out,z⟩,apply,done⟩ := unpack ok
    cases out with
    | normal v =>
      cases v <;> try cases done
      obtain ⟨_,valid,done⟩ := unpack done
      cases done
      cases of_decide_eq_true (guarded valid)
      exact ClassDefinition.install_iff.mp apply
    | _ => cases done
  · intro ok
    unfold define
    refine repack (ClassDefinition.install_iff.mpr ok) ?_
    exact repack (by rw [decide_eq_true (Eq.refl id)];rfl) rfl

theorem seed_facts (start : seed h name parent = (cls,t)) :
    t.node cls.prototype = some (proto parent) ∧
    t.node cls.ctor = some (fn parent name cls.prototype) ∧ cls.ctor ≠ cls.prototype := by
  let pair := h.allocate (proto parent)
  let ctor := fn parent name pair.1
  have a : pair.2.node pair.1 = some (proto parent) := Heap.node_allocate h _
  have b : pair.2.node (pair.2.allocate ctor).1 = none := Heap.allocate_fresh _ _
  cases start
  exact ⟨Heap.allocate_preserves a _,Heap.node_allocate _ _,fun eq =>
    by
      change (pair.2.allocate ctor).1 = pair.1 at eq
      rw [eq] at b
      rw [a] at b
      cases b⟩

theorem built (ok : build h name parent = some (cls,w)) :
    ∃ t, seed h name parent = (cls,t) ∧
      Defined t cls.prototype (key "constructor") (method cls.ctor) w ∧
      w.node cls.ctor = some (fn parent name cls.prototype) ∧
      w.node cls.prototype = some ((proto parent).put (key "constructor") (method cls.ctor)) := by
  unfold build at ok
  cases start : seed h name parent with
  | mk layout t =>
    rw [start] at ok
    obtain ⟨_,written,done⟩ := unpack ok
    cases done
    obtain ⟨alloc,ctor,ne⟩ := seed_facts start
    have created := ClassDefinition.creates (k := key "constructor") (d := method cls.ctor)
      alloc rfl rfl
    have eq := Option.some.inj (written.symm.trans (define_iff.mpr created))
    cases eq
    exact ⟨t,rfl,created,(Heap.node_setNode_other _ ne _).trans ctor,Heap.node_setNode alloc _⟩

theorem extends_iff : extendsParent h id = some (parent,t) ↔
    ClassDefinition.Selected (base id) h (.object id) (.normal parent,t) := by
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,ran,done⟩ := unpack ok
    cases out <;> cases done
    exact ClassDefinition.select_iff.mp ran
  · intro ok
    exact repack (ClassDefinition.select_iff.mpr ok) rfl

theorem parent_get (ok : extendsParent h id = some (parent,t)) :
    ∃ v, Objects.Get plain.calls h id (key "prototype") (.object id) h.nodes.length (.normal v,t) ∧
      ClassDefinition.checked id v = .normal parent := by
  obtain ⟨_,v,read,valid⟩ :=
    ClassDefinition.constructor_effect (ClassDefinition.select_iff.mpr (extends_iff.mp ok))
  exact ⟨v,Objects.get_iff.mpr read,valid⟩
end JsProof.Test262.ClassBuild
