import Test262ClassDynamicCompile

/-!
Use the existing generator intrinsic graph. The class machinery carries
the same nodes with an empty Script environment. The constructor and
prototype identities do not change at these type boundaries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

abbrev Graph := GeneratorMeta.World

def start : Graph := {helpers := .plain}

def boxes (g : Graph) : World := ⟨g.heap.nodes,{}⟩
def graph (h : World) : Graph := {helpers := .property,heap := ⟨h.nodes,()⟩}

theorem kept (h : World) (id : ObjectId) : (graph h).heap.node id = h.node id := rfl

def discover : Option (ObjectId × Graph) := do
  let (fn,t) := start.generator "" {}
  let obj ← t.heap.node fn
  let proto ← obj.prototype
  let .object id ← t.data proto (key "constructor") | none
  return (id,t)

theorem discovery :
    let (fn,t) := start.generator "" {}
    discover = some (GeneratorMeta.generatorCtor,t) ∧
    ∃ o, t.heap.node fn = some o ∧ o.prototype = some GeneratorMeta.generatorBase ∧
      Get GeneratorMeta.poisonCall t.heap GeneratorMeta.generatorBase (key "constructor")
        (.object GeneratorMeta.generatorBase) 12
        (.normal (.object GeneratorMeta.generatorCtor),t.heap) := by
  refine ⟨rfl,_,rfl,rfl,?_⟩
  exact GeneratorMeta.data_get (h := (start.generator "" {}).2) rfl _

def realm : Family → World
  | .ordinary => boxes start
  | .generator => boxes (start.generator "" {}).2

theorem constructor (family : Family) :
    (GeneratorMeta.intrinsicRole family.ctor).constructible = true ∧
    Get plain.calls (realm family) family.ctor (key "prototype") (.object family.ctor)
      (realm family).nodes.length (.normal (.object family.base),realm family) := by
  cases family <;> exact ⟨rfl,get_iff.mpr rfl⟩

structure Base where
  cls : Layout
  heap : World

def define (family : Family) (name : String) (h : World) : Option Base := do
  let (parent,t) ← ClassBuild.extendsParent h family.ctor
  let (cls,u) ← ClassBuild.build t name parent
  return ⟨cls,u⟩

def Defined (family : Family) (name : String) (h : World) (b : Base) :=
  ∃ parent t, ClassDefinition.Selected (ClassBuild.base family.ctor) h
    (.object family.ctor) (.normal parent,t) ∧
    ClassBuild.build t name parent = some (b.cls,b.heap)

variable {family : Family} {name : String} {h : World} {b : Base}

theorem defined_iff : define family name h = some b ↔ Defined family name h b := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,parent,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    cases done
    exact ⟨_,_,ClassBuild.extends_iff.mp parent,made⟩
  · rintro ⟨_,_,parent,made⟩
    cases b
    exact repack (ClassBuild.extends_iff.mpr parent) (repack made rfl)

theorem Defined.own_target (ok : Defined family name h b) :
    Get plain.calls b.heap b.cls.ctor (key "prototype") (.object b.cls.ctor)
      b.heap.nodes.length (.normal (.object b.cls.prototype),b.heap) := by
  obtain ⟨parent,_,_,made⟩ := ok
  obtain ⟨_,_,_,ctor,_⟩ := ClassBuild.built made
  cases size : b.heap.nodes.length with
  | zero =>
    have lt := Heap.node_lt ctor
    rw [size] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ =>
    have own : (ClassBuild.fn parent name b.cls.prototype).own (key "prototype") =
        some (.data (.object b.cls.prototype) false false false) :=
      Object.own_put _ _ _
    exact ⟨_,.own ctor own,.data⟩
end JsProof.Test262.ClassDynamic
