import Test262ArrowShapeRestricted

/-!
A named arrow is published as a var binding before any probe. Preserve
the same descriptor and binding on each step. Function expressions used as
harness callbacks and caught TypeErrors never escape, so their allocations
are outside the projected heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowShape
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (fn flag)

structure Binding where
  id : ObjectId
  global : Object
  heap : Store

def publish (l : Layout) : Option Binding := do
  let (i,h) := create (realm l) "arrowFn" .empty
  let g ← VariableGlobal.write (VariableGlobal.global "arrowFn") (.name "arrowFn") (.object i)
  pure ⟨i,g,h⟩

def binding (l : Layout) : Binding :=
  let (i,h) := create (realm l) "arrowFn" .empty
  ⟨i,VariableGlobal.store "arrowFn" (.object i),h⟩

theorem published (l) : publish l = some (binding l) :=
  repack (VariableGlobal.roundtrip "arrowFn" (.object (binding l).id)).1 rfl

theorem stable (l) :
    Live l (binding l).heap (binding l).id "arrowFn" .empty ∧
    (binding l).global.own (key "arrowFn") =
      some (.data (.object (binding l).id) true true false) ∧
    VariableGlobal.value (binding l).global (.name "arrowFn") = some (.object (binding l).id) :=
  ⟨(created (anchored l) "arrowFn" .empty).2.1,
    VariableGlobal.descriptor_after "arrowFn" _,(VariableGlobal.reads "arrowFn" _).1⟩

def restricted (l : Layout) (acts : List Action) : Option Store := do
  let state ← publish l
  let .object i ← VariableGlobal.value state.global (.name "arrowFn") | none
  loop i state.heap acts

structure Restricted (l : Layout) (acts : List Action) (u : Store) : Prop where
  declaration : publish l = some (binding l)
  trace : Trace (binding l).id (binding l).heap acts u
  final : Live l u (binding l).id "arrowFn" .empty

theorem restricted_iff {l acts u} :
    restricted l acts = some u ↔ Restricted l acts u := by
  have start := stable l
  have read : restricted l acts = loop (binding l).id (binding l).heap acts := by
    rw [restricted,published]
    simp only [Option.bind_eq_bind,Option.bind_some,start.2.2]
  rw [read,trace_iff]
  constructor
  · intro trace
    have final := (start.1.trace_iff.mp trace).2
    exact ⟨published l,trace,final.symm ▸ (start.1.trace acts).2⟩
  · exact fun r => r.trace

theorem restricted_result {l acts u} :
    Restricted l acts u ↔ acts.all Action.good = true ∧
      u = after l (binding l).id (binding l).heap acts := by
  constructor
  · exact fun r => (stable l).1.trace_iff.mp r.trace
  · intro ok
    refine ⟨published l,(stable l).1.trace_iff.mpr ok,?_⟩
    rw [ok.2]
    exact ((stable l).1.trace acts).2

theorem restricted_all {l acts u} (ok : Restricted l acts u) (other : Layout) :
    ∃ v, Restricted other acts v :=
  ⟨_,restricted_result.mpr ⟨(restricted_result.mp ok).1,rfl⟩⟩

def full (a b : Text) : List Action :=
  [.own .caller false a,.own .arguments false b,.get .caller,.put .caller,
    .get .arguments,.put .arguments]

/-- The two object literals are distinct, and both setter calls observe
the original arrow as receiver. The error objects do not escape the harness. -/
theorem four (l : Layout) (a b) :
    ∃ u, Restricted l (full a b) u ∧
      u.extra = [(l.getter .caller,.object 6,[]),(l.setter .caller,.object 6,[.object 7]),
        (l.getter .arguments,.object 6,[]),(l.setter .arguments,.object 6,[.object 8])] ∧
      u.node 7 = some literal ∧ u.node 8 = some literal :=
  ⟨_,restricted_result.mpr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩

end JsProof.Test262.ArrowShape
