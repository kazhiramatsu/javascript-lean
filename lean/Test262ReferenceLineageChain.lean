import Test262ReferenceLineageRealm
import Test262ReferenceFieldsEffects

/-!
The old object retains the original prototype after assignment to FooObj.prototype. A later allocation uses the replacement object. Every isPrototypeOf method lookup precedes evaluation of its argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceLineage
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)


inductive Owner where
  | base | foo | other

def owner (strict : Bool) (h : World) : Owner → Option (V × World)
  | .base => do
    let (.object 2,t) ← read "Object" strict h | none
    get t 2 (key "prototype")
  | .foo => do
    let (.object 21,t) ← read "FooObj" strict h | none
    get t 21 (key "prototype")
  | .other => read "protoObj" strict h

def test (strict : Bool) (h : World) (o : Owner) (x : String) :
    Option (Bool × World) := do
  let (.object receiver,t) ← owner strict h o | none
  let (.object 12,w) ← get t receiver (key "isPrototypeOf") | none
  let (.object i,u) ← read x strict w | none
  let (.normal result,z) ← Lineage.isPrototypeOf box u (.object receiver) (.object i) | none
  pure (result,z)

def declared (legacy : Bool) :=
  let h := ReferenceVoid.install (initial legacy) "FooObj" 0
  let names := ["__obj","protoObj","obj__","__foo"]
  let g := globalObject.put (key "FooObj") (cell (.object 21))
  h.setNode 0 (VariableHoist.populate false g (names.map key))

def prepare (strict : Bool) (h : World) : Option (Bool × World) := do
  let h ← put "__obj" empty h strict
  let (plain,h) ← test strict h .base "__obj"
  let h ← put "protoObj" empty h strict
  let h ← put "obj__" (constructor strict "FooObj" 21) h strict
  pure (plain,h)

def swap (strict : Bool) (h : World) : Option World := do
  let (.object i,t) ← read "FooObj" strict h | none
  let (new,u) ← read "protoObj" strict t
  write u i (key "prototype") new

def replacement (strict legacy : Bool) : Option (List Bool × World) := do
  let (a,h) ← prepare strict (declared legacy)
  let (b,h) ← test strict h .base "obj__"
  let (c,h) ← test strict h .foo "obj__"
  let (d,h) ← test strict h .other "obj__"
  let h ← swap strict h
  let (e,h) ← test strict h .other "obj__"
  let h ← put "__foo" (constructor strict "FooObj" 21) h strict
  let (f,h) ← test strict h .base "__foo"
  let (g,h) ← test strict h .foo "__foo"
  let (i,h) ← test strict h .other "__foo"
  pure ([a,b,c,d,e,f,g,i],h)

def bindings (fresh : Bool) :=
  let g := globalObject.put (key "FooObj") (cell (.object 21))
  let g := (g.put (key "__obj") (cell (.object 22))).put (key "protoObj") (cell (.object 23))
  let g := g.put (key "obj__") (cell (.object 24))
  g.put (key "__foo") (cell (if fresh then .object 25 else .undef))

def before (legacy : Bool) : World :=
  let h := (declared legacy).setNode 0 (bindings false)
  let h := ((h.allocate ordinary).2.allocate ordinary).2
  (h.allocate {prototype := some 20}).2

def after (legacy : Bool) := (before legacy).setNode 21 (fn 3 "FooObj" 0 [link 23 true])

def endHeap (legacy : Bool) :=
  (((after legacy).setNode 0 (bindings true)).allocate {prototype := some 23}).2

theorem prepared (strict legacy) :
    prepare strict (declared legacy) = some (true,before legacy) ∧
    swap strict (before legacy) = some (after legacy) ∧
    put "__foo" (constructor strict "FooObj" 21) (after legacy) strict = some (endHeap legacy) := by
  cases strict <;> cases legacy <;> exact ⟨rfl,rfl,rfl⟩

theorem replaced (strict legacy) : replacement strict legacy =
    some ([true,true,true,false,false,true,true,true],endHeap legacy) := by
  obtain ⟨start,replace,allocate⟩ := prepared strict legacy
  cases strict <;> cases legacy <;>
    exact repack start (repack rfl (repack rfl (repack rfl (repack replace
      (repack rfl (repack allocate (repack rfl (repack rfl (repack rfl rfl)))))))))

theorem distinct (legacy : Bool) :
    let h := endHeap legacy
    h.node 24 = some {prototype := some 20} ∧ h.node 25 = some {prototype := some 23} ∧
    Lineage.contains h 24 20 = some true ∧ Lineage.contains h 24 23 = some false ∧
    Lineage.contains h 25 23 = some true ∧ Lineage.contains h 25 20 = some false :=
  by cases legacy <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem existing {h : World} {o i g k old e c} (hit : h.node i = some g)
    (before : g.own k = some (.data old true e c))
    (other : h.node j = some o) (diff : j ≠ i) (new : V) :
    ∃ t, write h i k new = some t ∧ t.node j = some o ∧
      (t.node i).bind (fun n => n.own k) = some (.data new true e c) := by
  have own := ReferenceFields.found hit before
  refine ⟨_,ReferenceFields.write_iff.mpr ⟨_,own,.data (.replace hit before)⟩,
    (Objects.Heap.node_setNode_other _ diff _).trans other,?_⟩
  rw [Objects.Heap.node_setNode hit]
  exact Objects.Object.own_put ..

end JsProof.Test262.ReferenceLineage
