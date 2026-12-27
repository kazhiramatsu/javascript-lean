import Test262ClassDynamicRealm

/-!
After parsing the dynamic text, GetPrototypeFromConstructor reads
NewTarget.prototype. The generated function has that internal prototype,
an anonymous name and the exact formal count. Its own prototype is a
different fresh object with a constructor backlink only in normal mode.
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

def prototype (fn : ObjectId) : Family → Object
  | .ordinary =>
    { prototype := some GeneratorMeta.objectProto
      properties := [GeneratorMeta.hidden "constructor" (.object fn) true] }
  | .generator => GeneratorMeta.prototypeObject

def closure (proto : ObjectId) (code : Code) :=
  GeneratorMeta.fn proto "anonymous" code.parameters.length

def allocate (family : Family) (code : Code) (proto : ObjectId) (h : World) :
    Option (ObjectId × World) := do
  let (fn,t) := h.allocate (closure proto code)
  let (obj,u) := t.allocate (prototype fn family)
  let w ← ClassBuild.define u fn (key "prototype") (.data (.object obj) true false false)
  return (fn,w)

def Allocated (family : Family) (code : Code) (proto : ObjectId) (h : World)
    (fn : ObjectId) (w : World) :=
  ∃ t obj u, h.allocate (closure proto code) = (fn,t) ∧
    t.allocate (prototype fn family) = (obj,u) ∧
    ClassDefinition.Defined u fn (key "prototype") (.data (.object obj) true false false) w

def create (family : Family) (code : Code) (h : World) (newTarget : ObjectId) :
    Option (ObjectId × World) := do
  let (.normal (.object proto),t) ← Objects.get plain.calls h newTarget (key "prototype")
    (.object newTarget) h.nodes.length | none
  allocate family code proto t

def Created (family : Family) (code : Code) (h : World) (newTarget fn : ObjectId) (w : World) :=
  ∃ proto t, Get plain.calls h newTarget (key "prototype") (.object newTarget) h.nodes.length
    (.normal (.object proto),t) ∧ Allocated family code proto t fn w

variable {family : Family} {code : Code} {h t w : World} {newTarget fn proto : ObjectId}

theorem allocate_iff :
    allocate family code proto h = some (fn,w) ↔ Allocated family code proto h fn w := by
  constructor
  · intro ok
    obtain ⟨_,defined,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,rfl,rfl,ClassBuild.define_iff.mp defined⟩
  · rintro ⟨_,_,_,first,second,done⟩
    cases first
    cases second
    exact repack (ClassBuild.define_iff.mpr done) rfl

theorem create_iff :
    create family code h newTarget = some (fn,w) ↔ Created family code h newTarget fn w := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,proto,ok⟩ := unpack ok
    cases out with
    | normal v =>
      cases v with
      | object _ => exact ⟨_,_,get_iff.mpr proto,allocate_iff.mp ok⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,proto,made⟩
    exact repack (get_iff.mp proto) (allocate_iff.mpr made)

theorem Allocated.objects (made : Allocated family code proto h fn w) :
    ∃ obj o, w.node fn = some o ∧ o.own (key "prototype") =
      some (.data (.object obj) true false false) ∧ obj ≠ fn ∧
      w.node obj = some (prototype fn family) := by
  obtain ⟨_,obj,_,first,second,defined⟩ := made
  obtain ⟨⟨_,node,own⟩,_,keep⟩ := defined.effect
  cases first
  cases second
  have separate : (h.allocate (closure proto code)).2.nodes.length ≠ h.nodes.length := by
    change (h.nodes ++ [_]).length ≠ h.nodes.length
    rw [List.length_append]
    exact Nat.succ_ne_self _
  exact ⟨_,_,node,own,separate,(keep _ separate).trans (Heap.node_allocate _ _)⟩

theorem shape (proto : ObjectId) (code : Code) :
    (closure proto code).prototype = some proto ∧
    (closure proto code).own (key "length") =
      some (.data (num code.parameters.length) false false true) ∧
    (closure proto code).own (key "name") =
      some (.data (str "anonymous") false false true) := ⟨rfl,rfl,rfl⟩

theorem prototype_difference (fn : ObjectId) :
    (prototype fn .ordinary).own (key "constructor") =
      some (.data (.object fn) true false true) ∧
    (prototype fn .generator).own (key "constructor") = none ∧
    (prototype fn .generator).prototype = some GeneratorMeta.generatorProto :=
  ⟨rfl,rfl,rfl⟩
end JsProof.Test262.ClassDynamic
