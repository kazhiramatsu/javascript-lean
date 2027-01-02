import FlowTypedFreshBytes
import FlowTypedChangeFile
import Test262TypedChangePreserves

/-! The result buffer changes but every surviving source byte is
preserved. Both readbacks use the same updated store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangePreservesComposition
open TypedChangePreserves
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Encoding Admits)
open Objects.DataViews.Fresh (commit)
open TypedChange (Action Row)
open TypedChangeComposition (Opened opened_iff Body body_iff)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le : Bool} {xs : Column}
  {ops : List Action} {s t : Bytes} {log : Objects.DataViews.History}
  {a : Snapshot} {r : Row} {pick : Encoding} {p : TypedChangePreserves.Program}
open TypedStorage (materialize materialize_iff)

def Updated (r : Row) (a : Snapshot) (log : Objects.DataViews.History) (pick : Encoding)
    (post : Bytes) :=
  let dst := output r a
  Trace (materialize dst.view.buffer pick log) a.bytes () post ∧
    (∀ b, b ≠ dst.view.buffer → ∀ i, post b i = a.bytes b i) ∧
    (∀ i, post dst.view.buffer i = Objects.DataViews.replay pick log dst.view.buffer i) ∧
    TypedStorage.Image {a with bytes:=post} r.origin.cells ∧
    TypedStorage.Image ⟨dst,a.little,post⟩ r.expected

theorem updated_iff : Updated r a log pick t ↔
    t = commit a.bytes (output r a).view.buffer pick log ∧ After r a log pick := by
  constructor
  · rintro ⟨ran,unchanged,allocated,before,after⟩
    have eq := materialize_iff.mp ran
    subst t
    exact ⟨rfl,⟨rfl,unchanged,allocated⟩,TypedStorage.image_iff.mp before,
      TypedStorage.image_iff.mp after⟩
  · rintro ⟨rfl,frame,before,after⟩
    exact ⟨materialize_iff.mpr rfl,frame.unchanged,frame.initialized,
      TypedStorage.image_iff.mpr before,TypedStorage.image_iff.mpr after⟩

end JsProof.Test262.TypedChangePreservesComposition
