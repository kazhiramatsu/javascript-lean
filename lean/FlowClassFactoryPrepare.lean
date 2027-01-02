import FlowClassFactoryBody
import FlowClassFactoryEnter
import Test262StringFactoryStart

/-! The public constructor and the variable for the result are installed before evaluating prior declarations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World getter)
open StringScripts.StringFlow (V allocate)
open StringCalls (remember)

open Flow.ConstructorPair (pair pair_iff)
open StringCoercion.ScopeFlow (declarations declarations_iff)

def fresh (h : World) : Frame := ⟨⟨h,[]⟩,[]⟩

def hoist (b : Build) : Flow.Linear.Code World ObjectId :=
  (pair keys 0).bind fun ids =>
    .read fun t => .write (remember b.instanceName .undef t) <|
    .read fun w => .write (remember b.functionName (.object ids.1) w) (.done ids.1)

theorem declared_iff {b h fn w} : declareIn b h = (fn,w) ↔ Declared b h fn w := by
  refine ⟨declared,?_⟩
  rintro ⟨p,t,made,_,_,_,_,rfl⟩
  rw [declareIn,made]

theorem hoist_iff {b h fn w} : Runs machine (hoist b) h fn w ↔ Declared b h fn w := by
  rw [hoist,Runs.bind_iff]
  constructor
  · rintro ⟨⟨id,p⟩,t,alloc,publish⟩
    rw [Runs.read_iff,Runs.write_iff,Runs.read_iff,Runs.write_iff] at publish
    cases publish
    apply declared
    rw [declareIn,pair_iff.mp alloc]
  rintro ⟨p,t,alloc,_,_,_,_,rfl⟩
  exact ⟨(fn,p),t,pair_iff.mpr alloc,.read (.write (.read (.write .done)))⟩

def prepare (b : Build) : Code ObjectId :=
  (heap.embed (hoist b)).bind fun fn =>
  (scope.embed (declarations b.declarations)).bind fun _ => .done fn

theorem prepare_iff {b h fn u} :
    Runs machine (prepare b) (fresh h) fn u ↔
      ∃ w ready, Declared b h fn w ∧ StringCoercion.Prepared ⟨w,[]⟩ b.declarations ready ∧
        u = ⟨ready,[]⟩ := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨id,_,first,rest⟩
    obtain ⟨w,made,rfl⟩ := heap.frame.mp first
    obtain ⟨_,_,ds,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨ready,ran,rfl⟩ := scope.frame.mp ds
    cases done
    exact ⟨w,ready,hoist_iff.mp made,declarations_iff.mp ran,rfl⟩
  rintro ⟨w,ready,made,ds,rfl⟩
  exact ⟨fn,_,heap.frame.mpr ⟨w,hoist_iff.mpr made,rfl⟩,
    .bind (scope.frame.mpr ⟨ready,declarations_iff.mpr ds,rfl⟩) .done⟩

end JsProof.Test262.StringFactory.FactoryFlow
