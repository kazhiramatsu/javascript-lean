import Test262ClassExtendsInvalid

/-!
Once a bound constructor has an own object-valued prototype it can
serve as the parent. Construction through the child preserves the
child's newTarget across the bound function's target substitution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)
open ObjectBox (Brand)

def boundOps (id : ObjectId) :=
  bound.ops id Brand.function.prototype (ordinaryGet plain.calls)

def wrapped (target id : ObjectId) : ClassDefault.Build := fun h args nt =>
  ClassDefault.base .empty h args (ClassDefault.bindTarget id target nt)

def create (target id : ObjectId) (layout : Layout) (h : World) :=
  ClassDefault.defaultBuild layout.ctor id (wrapped target id) h [] layout.ctor

def newProto (h : World) := h.allocate {prototype := some Brand.ordinary.prototype}

def boundClass : Option World := do
  let (target,id,h) ← boundPlain SuperErrors.initial
  let (proto,t) := newProto h
  let u ← ClassDefault.putField t id "prototype" (.object proto)
  let (.normal parent,v) ← ClassDefinition.select (boundOps id) u (.object id) | none
  let (layout,w) ← ClassBuild.build v "C" parent
  guard (decide (layout.ctor ≠ id))
  let (self,z) ← create target id layout w
  let actual ← ClassDefault.prototypeOf z (.object self)
  guard (decide (ObjectBox.read z layout.ctor (key "prototype") = some actual))
  return z

def BoundClass (z : World) :=
  ∃ target id h u parent v layout w self actual, boundPlain SuperErrors.initial = some (target,id,h) ∧
    Objects.Set plain.calls (newProto h).2 id (key "prototype") (.object (newProto h).1)
      (.object id) (newProto h).2.nodes.length (.normal true,u) ∧
    ClassDefinition.Selected (boundOps id) u (.object id) (.normal parent,v) ∧
    ClassBuild.build v "C" parent = some (layout,w) ∧ layout.ctor ≠ id ∧
    create target id layout w = some (self,z) ∧
    ClassDefault.prototypeOf z (.object self) = some actual ∧
    ObjectBox.read z layout.ctor (key "prototype") = some actual

theorem boundClass_iff {z : World} : boundClass = some z ↔ BoundClass z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_,_⟩,target,ok⟩ := unpack ok
    obtain ⟨_,written,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,selected,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨⟨_,_⟩,built,ok⟩ := unpack ok
    obtain ⟨_,ne,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨_,same,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,_,_,_,_,target,ClassDefault.field_iff.mp written,
      ClassDefinition.select_iff.mp selected,built,of_decide_eq_true (guarded ne),made,seen,
      of_decide_eq_true (guarded same)⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,target,written,selected,built,ne,made,seen,same⟩
    unfold boundClass
    refine repack target (repack (ClassDefault.field_iff.mpr written) ?_)
    refine repack (ClassDefinition.select_iff.mpr selected) (repack built ?_)
    refine repack (by rw [decide_eq_true ne];rfl) (repack made (repack seen ?_))
    exact repack (by rw [decide_eq_true same];rfl) rfl

theorem newTarget {target id self : ObjectId} {layout : Layout} {w z : World}
    (ne : layout.ctor ≠ id) (ok : create target id layout w = some (self,z)) :
    ClassDefault.parent layout.ctor w = (.ok id,w) ∧
    ClassDefault.Built .empty w [] layout.ctor self z := by
  obtain ⟨found,_,forward,constructed⟩ := ClassDefault.default_iff.mp ok
  cases forward
  rw [wrapped,ClassDefault.bindTarget,ite_eq_right ne] at constructed
  exact ⟨found,ClassDefault.built_iff.mp constructed⟩
end JsProof.Test262.ClassExtends
