import FlowTypedCtorNewSource
import Test262TypedCtorBacked

/-! Attach the full view and check the resulting geometry.
These source objects are local to the test. No concurrent writer is
published. The read model starts with zeroed backing bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBackedComposition
open TypedCtorBacked
open Flow.Linear (Code machine expansion effect sequence fetch isolate isolate_iff)
open Objects.TypedArrays (Element Witness)
open TypedArrayStates (bufferId)
open TypedArrayFamily (Factory Features address projection)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
open TypedArrayFactoryComposition (followed required)
open TypedIntrinsic (dispatch dispatches read read_iff)
open DataViewFlow (Trace)
variable {p : TypedCtorBacked.Program} {e d : Element} {n : Nat} {shared le : Bool}
  {w : Witness}
open Objects.TypedArrays.Construction (layout initialized_iff)
open TypedCtorNewComposition (acquire acquire_iff)

def prototype (e : Element) : Code Unit Unit :=
  let h := projection e .constructor (.named "prototype")
  executeAt (read TypedCtorProto.calls (address .constructor e)
    (TypedArrayProperties.propertyKey (.named "prototype")) 1)
    h (.normal (.object (address .prototype e))) h

theorem prototype_iff : Trace (prototype e) () () () ↔
    TypedArrayInstances.PrototypeRead e (address .prototype e) := by
  constructor
  · exact fun _ => TypedArrayInstances.prototype_read _
  · intro known
    exact executeAt_iff.mpr (Flow.VM.execution_iff.mpr (read_iff.mpr (known TypedCtorProto.calls)))

def attach (e : Element) (n : Nat) : Code Unit Unit :=
  fetch (layout e (.buffer bufferId n)) fun g =>
    (expect (g.attach = some bufferId)).bind fun _ => expect (g.count = n/e.bytes)

theorem attach_iff : Trace (attach e n) () () () ↔
    Objects.TypedArrays.Construction.Initialized e (.buffer bufferId n) (attached e n) := by
  rw [attach,← initialized_iff]
  cases layout e (.buffer bufferId n) with
  | none => exact ⟨fun h => (by cases Flow.VM.execution_iff.mp h),fun h => nomatch h⟩
  | some g =>
    rw [Flow.Linear.fetch,followed,expect_iff,expect_iff]
    cases g
    constructor
    · rintro ⟨rfl,rfl⟩; rfl
    · intro eq;cases eq;exact ⟨rfl,rfl⟩

def origin (shared : Bool) (n : Nat) (e : Element) : Code Unit Unit :=
  (acquire e (source shared n)).bind fun _ =>
  (prototype e).bind fun _ =>
  (attach e n).bind fun _ =>
  (expect ((sample e n).view.buffer = bufferId)).bind fun _ =>
  (expect ((sample e n).capacity = .live n)).bind fun _ =>
  expect ((sample e n).length = some (n/e.bytes))

theorem origin_iff : Trace (origin shared n e) () () () ↔ View shared n e := by
  rw [origin,followed,acquire_iff,followed,prototype_iff,followed,attach_iff,followed,
    expect_iff,followed,expect_iff,expect_iff]
  exact ⟨fun ⟨made,proto,indexed,view,measure,count⟩ =>
    ⟨rfl,made,indexed,proto,view,measure,count,TypedCtorCopy.cleared _⟩,
    fun h => ⟨h.made,h.prototype,h.indexed,h.view,h.measure,h.count⟩⟩

end JsProof.Test262.TypedCtorBackedComposition
