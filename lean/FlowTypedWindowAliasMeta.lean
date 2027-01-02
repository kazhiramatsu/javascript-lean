import FlowTypedProjectionShape
import FlowTypedWindowNative
import Test262TypedWindowAlias

/-! A source-only ordinary property is installed before constructor
lookup. The new object is still distinct when backing storage aliases. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAliasComposition
open TypedWindowAlias
open TypedWindow (op output post rebase)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Method Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original resultId sourceBuffer)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open ByteConversions (Column)
open Values (Datum)
variable {e : Element} {f : Factory} {w : Witness} {cut : Span} {m : Method}
  {a : Input} {q : Probe} {le added : Bool} {mem h t : Bytes} {x y : Datum}
  {xs ys zs : Column} {i : Nat}
open TypedTransform.Projection (foo first plain start)
open TypedProjectionComposition (Write write_iff choose_iff identifies_iff parents_iff instance_iff)
open TypedSpeciesComposition (allocate allocate_iff)
open TypedCtorNewComposition (expect expect_iff)

def Shape (added : Bool) :=
  (added = true → TypedArrayIndex.Classified foo .ordinary ∧
    Write start foo (num 42) (before added)) ∧
  TypedProjectionComposition.Checked (before added) (after added) ∧
  (added = true → (after added).node 0 = some first) ∧
  (after added).node resultId = some plain

theorem shape_iff : Shape added ↔ Metadata added := by
  constructor
  · rintro ⟨written,created,retained,empty⟩
    exact ⟨fun yes => ⟨(written yes).1,write_iff.mp (written yes).2⟩,
      choose_iff.mp created.selected,created.events,identifies_iff.mp created.src,
      identifies_iff.mp created.dst,instance_iff.mp created.instanceOf,
      parents_iff.mp created.parents,retained,empty⟩
  · intro ok
    exact ⟨fun yes => ⟨(ok.set yes).1,write_iff.mpr (ok.set yes).2⟩,
      ⟨choose_iff.mpr ok.selectionOK,ok.events,identifies_iff.mpr ok.src,
        identifies_iff.mpr ok.dst,instance_iff.mpr ok.instanceOf,parents_iff.mpr ok.prototype⟩,
      ok.retained,ok.empty⟩

def Built (w : Witness) (cut : Span) (m : Method) (added : Bool) :=
  let args := cut.arguments w.view m
  let dst := output w cut m
  TypedWindow.Native w args dst ∧ Trace (expect (dst.id ≠ w.id)) () () () ∧
    Trace (allocate 2 args dst id w) (before added) (.normal dst) (after added)

theorem built_iff : Built w cut m added ↔ Created w cut m added := by
  unfold Built Created
  dsimp only
  rw [expect_iff,Trace,Flow.VM.execution_iff,allocate_iff]

end JsProof.Test262.TypedWindowAliasComposition
