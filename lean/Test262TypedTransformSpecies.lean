import Test262TypedTransformSyntax
import ObjectHasInstance

/-!
Projection onto the properties observed by the species algorithm and the result assertions. TypedArray brand checks use a separate, concrete element witness. Each call has a fresh result distinct from the observed source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedSpecies (resultId outputBuffer sourceBuffer Memory selection call)
open TypedArrays.Species (Produced Sufficient)
open SpeciesConstructor (ctorKey Selected)

namespace Projection

def proto := key "prototype"
def foo := key "foo"
def bar : Key := .symbol 17
def plain : Object := {prototype:=some 1}
def first := plain.put foo (.fresh (num 42))
def second := first.put bar (.fresh (num 1))
def start : Memory :=
  TypedSpecies.initial.setNode 2
    {prototype:=some 14,properties:=[(proto,.data (.object 1) false false false)]}
def middle := start.setNode 0 first
def before (extra : Bool) := if extra then middle.setNode 0 second else start
def after (extra : Bool) := (call 15 (.object 2) [] (before extra)).2

def ordinary : HasInstance.Ops TypedSpecies.State :=
  ⟨fun _ i => decide (i = 2),fun _ _ => none,fun _ _ _ => none,
    fun h i => get call h i proto (.object i) 4,HasInstance.ordinaryWalk⟩

theorem added :
    TypedArrayIndex.Classified foo .ordinary ∧ TypedArrayIndex.Classified bar .ordinary ∧
    Objects.Set call start 0 foo (num 42) (.object 0) 4 (.normal true,middle) ∧
    Objects.Set call middle 0 bar (num 1) (.object 0) 4 (.normal true,before true) :=
  ⟨TypedArrayIndex.classified_iff.mp rfl,TypedArrayIndex.classified_iff.mp rfl,
    Objects.set_iff.mpr rfl,Objects.set_iff.mpr rfl⟩

structure SameKind (extra : Bool) : Prop where
  selected : Selected selection (before extra) 0 (.normal 2,after extra)
  events : (after extra).extra.calls = [⟨15,.object 2,[]⟩]
  src : Get call (after extra) 0 ctorKey (.object 0) 4 (.normal (.object 2),after extra)
  dest : Get call (after extra) resultId ctorKey (.object resultId) 4
    (.normal (.object 2),after extra)
  instanceOf : HasInstance.ResultOf ordinary (after extra) (.object 2) (.object resultId)
    (.normal true,after extra)
  parent : ∀ r, Lineage.objectGet r (after extra) (.object resultId) =
      some (.normal (.object 1),after extra) ∧
    Lineage.objectGet r (after extra) (.object 0) = some (.normal (.object 1),after extra)
  own : (after extra).node resultId = some plain ∧ plain.own foo = none ∧ plain.own bar = none
  retained : extra = true → (after extra).node 0 = some second ∧
    second.own foo = some (.fresh (num 42)) ∧ second.own bar = some (.fresh (num 1))

theorem same_kind (extra : Bool) : SameKind extra := by
  cases extra <;>
    refine ⟨SpeciesConstructor.run_iff.mp rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,
      HasInstance.run_iff.mp rfl,fun _ => ⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_⟩
  · intro h;cases h
  · exact fun _ => ⟨rfl,rfl,rfl⟩

def source (src : Witness) : Witness :=
  {src with id:=0,view:={src.view with buffer:=sourceBuffer}}

def Creates (src : Witness) (extra : Bool) (n : Nat) : Prop :=
  let dst := fresh src.view.element n
  let args := TypedArrays.Species.Arguments.size n
  SameKind extra ∧
    Produced (TypedSpeciesDefault.returned 2 args dst id) (source src) args
      (before extra) (.normal dst,after extra) ∧
    TypedSpeciesDefault.Native (source src) args dst

theorem creates (src : Witness) (extra : Bool) (n : Nat) : Creates src extra n := by
  have resolved := same_kind extra
  have enough : Sufficient (source src).view.element (.size n) (fresh src.view.element n) :=
    ⟨⟨_,fresh_length _ _,Nat.le_refl _⟩,rfl⟩
  exact ⟨resolved,TypedSpeciesDefault.produced (src:=source src) resolved.selected enough id,.size⟩

end Projection
end JsProof.Test262.TypedTransform
