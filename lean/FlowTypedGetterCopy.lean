import FlowTypedGetterView

/-! A copied view starts at byte offset zero in a distinct backing
store. Check the source extent and content type before using that
geometry to read the new receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetterComposition
open TypedGetter
open TypedArrayInstances (Getter initial)
open TypedArrayBrands (Store Observation number string)
open TypedArrayStates (Layout targetId firstId bufferId target)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code fetch effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {g : Getter} {h t : Store} {e : Element} {f : Factory}
  {n off : Nat} {trial : Trial} {p : TypedGetter.Program}
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Construction (Geometry Initialized initialized_iff)
open Objects.TypedArrays.Species (big)

def newShape (e : Element) (w : Witness) : Code Unit Geometry :=
  fetch w.length fun len => require (decide (big w.view.element = big e) = true) <| .done ⟨none,len⟩

theorem shape_iff {w : Witness} {shape : Geometry} :
    Trace (newShape e w) () shape () ↔ Initialized e (.copy w) shape := by
  rw [Trace,Flow.Linear.trace_iff,← initialized_iff,newShape,Flow.Linear.lookup,
    Objects.TypedArrays.Construction.layout]
  cases w.length with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some len =>
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.require_eq]
    cases (guard (decide (big w.view.element = big e) = true) : Option Unit) with
    | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
    | some =>
      change some ((⟨none,len⟩ : Geometry),()) = some (shape,()) ↔
        some (⟨none,len⟩ : Geometry) = some shape
      rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

def Fresh (n off expected : Nat) (e : Element) (f : Factory) :=
  let w := source e f n off
  Explicit n off e f ∧ Trace (newShape e w) () ⟨none,n-off⟩ () ∧
  (Geometry.witness ⟨none,n-off⟩ e (targetId+1)).view.buffer ≠ w.view.buffer ∧
  DirectRead (n-off) e .byteOffset (number expected)

theorem fresh_iff {expected : Nat} : Fresh n off expected e f ↔ Copied n off expected e f :=
  ⟨fun ⟨o,c,a,r⟩ => ⟨explicit_iff.mp o,shape_iff.mp c,a,direct_iff.mp r⟩,
    fun ok => ⟨explicit_iff.mpr ok.fromView,shape_iff.mpr ok.shape,ok.fresh,
      direct_iff.mpr ok.read⟩⟩

end JsProof.Test262.TypedGetterComposition
