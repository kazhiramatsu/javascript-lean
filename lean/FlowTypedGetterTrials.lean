import FlowTypedGetterInherit
import FlowTypedGetterCopy
import FlowTypedSetStoreHistory

/-! Every successful factory iteration constructs a via-view,
including when a direct zero-length probe precedes that view. -/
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
open TypedArraySetup (Request)
open TypedSliceDetachComposition (Allocated allocated_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (build actual)
open TypedCtorNewComposition (expect expect_iff)

def PropertyReads (e : Element) (f : Factory) : Trial → Prop
  | .tag n => Metadata e "name" (string e.name) ∧
      Trace (expect (TypedArrayProperties.propertyKey Getter.tag.key = .symbol 1)) () () () ∧
      FactoryRead n e f .tag (string e.name)
  | .buffer n => Explicit n 0 e f ∧
      TypedStorage.Returned (span e f n 0) (.live (n*e.bytes)) .buffer (.object bufferId)
  | .inherits n => Allocated (.via n) e f ∧ Edge ((Request.via n).layout e f) (n*e.bytes)
  | .size bytes first n expected =>
      (bytes = true → Metadata e "BYTES_PER_ELEMENT" (number e.bytes) ∧ Exact (expected*e.bytes)) ∧
      DirectRead 0 e (sizeKey bytes) (number first) ∧
      FactoryRead n e f (sizeKey bytes) (amount e bytes expected)
  | .offset first off n m last =>
      Metadata e "BYTES_PER_ELEMENT" (number e.bytes) ∧ Exact (off*e.bytes) ∧
      DirectRead 0 e .byteOffset (number first) ∧ Explicit n off e f ∧
      TypedStorage.Returned (span e f n off) (.live (n*e.bytes)) .byteOffset (number (off*e.bytes)) ∧
      Fresh m off last e f

theorem reads_iff : PropertyReads e f trial ↔ TypedGetter.Runs e f trial := by
  cases trial with
  | tag => exact and_congr name_iff (and_congr expect_iff factory_iff)
  | buffer => exact and_congr explicit_iff TypedStorage.returned_iff
  | inherits => exact and_congr allocated_iff edge_iff
  | size =>
    refine and_congr ?_ (and_congr direct_iff factory_iff)
    exact forall_congr' fun _ => and_congr width_iff Iff.rfl
  | offset =>
    exact and_congr width_iff (and_congr Iff.rfl (and_congr direct_iff (and_congr explicit_iff
      (and_congr TypedStorage.returned_iff fresh_iff))))

def extent : Trial → Nat
  | .tag n | .buffer n | .inherits n | .size _ _ n _ | .offset _ _ n _ _ => n

def construct (trial : Trial) (f : Factory) (e : Element) : Code Unit Unit :=
  let q := Request.via (extent trial)
  assertResult (build q e f) (actual q e f)

theorem constructed (reads : PropertyReads e f trial) :
    Trace (construct trial f e) () () () := by
  unfold construct
  apply assert_iff.mpr
  cases trial with
  | tag => exact reads.2.2.1
  | buffer => exact reads.1.1
  | inherits => exact reads.1
  | size => exact reads.2.2.1
  | offset => exact reads.2.2.2.1.1

theorem visit_iff :
    (Trace (construct trial f e) () () () ∧ PropertyReads e f trial) ↔
      TypedGetter.Runs e f trial :=
  ⟨fun ok => reads_iff.mp ok.2,
    fun ok => ⟨constructed (reads_iff.mpr ok),reads_iff.mpr ok⟩⟩

end JsProof.Test262.TypedGetterComposition
