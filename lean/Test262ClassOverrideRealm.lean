import Test262ClassOverrideRead
import Test262SuperErrorsRealm

/-!
Prepare the actual heritage, including literal accessor assignment or
Object.defineProperty as applicable. The static case passes a descriptor
object through ToPropertyDescriptor. Both use a fresh parent function.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassOverride
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ObjectBox (Brand)

structure Root where
  id : ObjectId
  setter : ObjectId
  heap : World

def descriptorHooks : Properties.Hooks State where
  call := plain.calls
  callable h i := ObjectBox.callable h i

def staticSetter (id : ObjectId) (h : World) : Option Root := do
  let (.object setter,t) := ObjectBox.generated h .undef | none
  let (obj,t) := ObjectBox.literalObject t [(key "set",.object setter)]
  let (.normal (.object base),w) ← Properties.defineProperty .object descriptorHooks t t.nodes.length
    (.object id) (key "staticM") obj | none
  guard (decide (id = base))
  return ⟨id,setter,w⟩

def instanceSetter (id : ObjectId) (name : String) (h : World) : Option Root := do
  let (proto,t) := h.allocate {prototype := some Brand.ordinary.prototype}
  let (fn,t) := t.allocate (ObjectBox.functionObject 1)
  let w ← ClassBuild.define t proto (key name) (.accessor none (some fn) true true)
  let w ← ClassDefault.putField w id "prototype" (.object proto)
  return ⟨id,fn,w⟩

def prepare (target : Target) : Option Root := do
  if target = .valueOf then
    return ⟨Brand.ordinary.ctor,Brand.ordinary.method,SuperErrors.initial⟩
  let (.object id,h) := ObjectBox.generated SuperErrors.initial .undef | none
  if target.isStatic then staticSetter id h else instanceSetter id target.name h

def Target.ctorName : Target → String
  | .valueOf => "Obj"
  | _ => "C"

def Target.inherited (fn : ObjectId) : Target → Descriptor
  | .valueOf => ClassDefinition.method fn
  | .staticMethod => .accessor none (some fn) false false
  | _ => .accessor none (some fn) true true

def Target.parent (p : Parent) (target : Target) :=
  if target.isStatic then some p.ctor else p.proto

structure Site where
  base : Root
  parent : Parent
  cls : Layout
  source : ObjectId
  fn : ObjectId
  heap : World

def seed (target : Target) (parent : Parent) (h : World) : Option (Layout × ObjectId × World) := do
  if target = .constructor then
    let (cls,w) := ClassBuild.seed h target.ctorName parent
    return (cls,cls.ctor,w)
  let (cls,w) ← ClassBuild.build h target.ctorName parent
  let (fn,w) := w.allocate (ObjectBox.functionObject 0)
  return (cls,fn,w)

def Target.setup (target : Target) : Option Site := do
  let root ← prepare target
  let (parent,t) ← ClassBuild.extendsParent root.heap root.id
  let owner ← target.parent parent
  let (cls,fn,u) ← seed target parent t
  return ⟨root,parent,cls,owner,fn,u⟩

theorem Target.setup_parent {target : Target} {s : Site} (ok : target.setup = some s) :
    prepare target = some s.base ∧
    ∃ v t, Get plain.calls s.base.heap s.base.id (key "prototype") (.object s.base.id)
      s.base.heap.nodes.length (.normal v,t) ∧ ClassDefinition.checked s.base.id v = .normal s.parent ∧
      target.parent s.parent = some s.source ∧
      seed target s.parent t = some (s.cls,s.fn,s.heap) := by
  obtain ⟨_,prepared,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,selected,ok⟩ := unpack ok
  obtain ⟨_,source,ok⟩ := unpack ok
  obtain ⟨⟨_,_,_⟩,seeded,done⟩ := unpack ok
  cases done
  obtain ⟨_,get,valid⟩ := ClassBuild.parent_get selected
  exact ⟨prepared,_,_,get,valid,source,seeded⟩

def Site.prior (s : Site) (target : Target) : Found :=
  ⟨s.source,target.inherited s.base.setter⟩

def Site.overrides (s : Site) (target : Target) : Bool :=
  decide (search s.heap (target.owner s.cls) (key target.name) s.heap.nodes.length =
    some (some (s.prior target)))

def Inherited (target : Target) (s : Site) :=
  Search s.heap (target.owner s.cls) (key target.name) s.heap.nodes.length (some (s.prior target))

theorem overrides_iff {target : Target} {s : Site} :
    s.overrides target = true ↔ Inherited target s :=
  ⟨fun ok => search_iff.mpr (of_decide_eq_true ok),fun ok => decide_eq_true (search_iff.mp ok)⟩
end JsProof.Test262.ClassOverride
