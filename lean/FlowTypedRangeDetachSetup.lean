import FlowTypedRangeDense
import FlowTypedRangeSeries
import FlowTypedArrayFactoryDetach
import Test262TypedRangeDetach

/-! Large typed receivers use the helper's own allocation limit.
The ordinary Array supplying an initializer and the typed target each
receive their own sequence of stores. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetachComposition
open TypedRangeDetach
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (step step_iff select Found found_iff Across across_iff)
open GeneratorMeta (num)
open TypedArrayStates (Layout)
open TypedArraySetup (factories)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedRangeDetach.Program} {e : Element} {f : Factory} {n v : Nat}
  {h t : Memory} {out : Objects.Completion Command} {q : Request}
open Objects.DataViews (zeros)
open TypedArraySetup (plan maximum)
open TypedArrayFactoryComposition (prototype prototype_iff execute execute_iff validate validate_iff
  detachView release)
open Flow.DenseFill (Built prefix_iff)

def Dense (n v : Nat) := Built (some 1) n (num v) n ∧ n ≤ Objects.Arrays.maxLength

theorem dense_iff : Dense n v ↔ DenseInput n v := by
  rw [Dense,prefix_iff (Nat.le_refl _)]
  open Objects.Arrays.DenseFill in
    exact ⟨fun ok => ⟨resized _ _ _,fun _ hit => each _ _ (Objects.Arrays.length_bound ok.size) hit,
      ok⟩,fun ok => ok.2.2⟩

def Configured (n : Nat) (e : Element) (f : Factory) :=
  Trace (expect (room n e * 2 ≤ 1048576)) () () () ∧
  Trace (execute (plan (room n e) f)) ⟨0,0⟩ () ⟨room n e,maximum (room n e) f⟩ ∧
  Trace (expect ((TypedArrayBrands.Node.concrete e).constructible = true)) () () () ∧
  Trace (prototype e) () () () ∧
  Trace (validate (.via n) e f) () (active n e f) () ∧
  Trace (expect ((active n e f).length = some n)) () () () ∧
  Trace (detachView (layout n e f)) (.live (room n e)) () .detached

theorem configured_iff : Configured n e f ↔ Prepared n e f := by
  rw [Configured,expect_iff,execute_iff,expect_iff,prototype_iff,validate_iff,expect_iff,release]
  constructor
  · rintro ⟨bound,alloc,construct,proto,⟨live,_⟩,len,detach,_⟩
    exact ⟨bound,alloc,construct,proto,live,len,detach⟩
  · intro ok
    exact ⟨ok.limit,ok.allocated,ok.constructible,ok.prototype,⟨ok.live,rfl⟩,ok.length,ok.detach,rfl⟩

def Started (p : TypedRangeDetach.Program) (e : Element) (f : Factory) :=
  ∀ le, ∃ h, Trace (TypedFill.fill (active p.count e f) le 0
    (List.replicate p.count p.init.cell)) zeros () h

theorem started_iff : Started p e f ↔
    ∀ le, ∃ h, TypedArrayIndex.Filled (active p.count e f) le 0
      (List.replicate p.count p.init.cell) zeros h := by
  constructor
  · intro all le
    obtain ⟨h,run⟩ := all le
    exact ⟨h,TypedFill.filled run⟩
  · intro all le
    obtain ⟨_,proof⟩ := all le
    obtain ⟨h,run,_⟩ := TypedFill.canonical proof
    exact ⟨h,run⟩

end JsProof.Test262.TypedRangeDetachComposition
