import Test262ClassDynamicCreate

/-!
Function metadata after installing the prototype property. Its configurable
name and length survive. The internal prototype comes directly from the
derived constructor, while the instance prototype is newly allocated.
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

variable {family : Family} {code : Code} {h w : World} {fn proto : ObjectId}
  {name : String} {before : World} {b : Base}

theorem Allocated.complete (made : Allocated family code proto h fn w) :
    ∃ obj, w.node fn = some ((closure proto code).put (key "prototype")
        (.data (.object obj) true false false)) ∧ w.node obj = some (prototype fn family) ∧
      obj ≠ fn := by
  obtain ⟨t,obj,u,first,second,defined⟩ := made
  have hit : t.node fn = some (closure proto code) := by
    cases first;exact h.node_allocate _
  have present : u.node fn = some (closure proto code) := by
    cases second;exact Heap.allocate_preserves hit _
  have simple := ClassDefinition.creates (k := key "prototype")
    (d := .data (.object obj) true false false) present rfl rfl
  have same := Option.some.inj ((ClassBuild.define_iff.mpr defined).symm.trans
    (ClassBuild.define_iff.mpr simple))
  have ne : obj ≠ fn := by
    intro eq
    have old : t.node obj = none := by cases second;exact Heap.allocate_fresh t (prototype fn family)
    rw [eq,hit] at old
    cases old
  have objNode : u.node obj = some (prototype fn family) := by
    cases second;exact t.node_allocate _
  exact ⟨obj,by rw [same];exact Heap.node_setNode present _,
    (defined.effect.2.2 _ ne).trans objNode,ne⟩

def Metadata (family : Family) (code : Code) (proto fn : ObjectId) (h : World) :=
  ∃ o obj, h.node fn = some o ∧ o.prototype = some proto ∧
    o.own (key "name") = some (.data (str "anonymous") false false true) ∧
    o.own (key "length") = some (.data (num code.parameters.length) false false true) ∧
    o.own (key "prototype") = some (.data (.object obj) true false false) ∧
    h.node obj = some (prototype fn family) ∧ obj ≠ fn

theorem Allocated.metadata (made : Allocated family code proto h fn w) :
    Metadata family code proto fn w := by
  obtain ⟨obj,installed,node,ne⟩ := made.complete
  exact ⟨_,_,installed,rfl,rfl,rfl,rfl,node,ne⟩

theorem Created.metadata (base : Defined family name before b)
    (made : Created family code b.heap b.cls.ctor fn w) :
    Metadata family code b.cls.prototype fn w := by
  obtain ⟨_,_,get,allocated⟩ := made
  have same := (get_iff.mp base.own_target).symm.trans (get_iff.mp get)
  cases same
  exact allocated.metadata
end JsProof.Test262.ClassDynamic
