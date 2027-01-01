import FlowDataViewEvents
import FlowLinearGuard
import Test262TypedArrayIndexFill

/-!
Memory is a function of buffer identity and byte index. Pointwise
agreement is sufficient to transfer every read through a Span. This
avoids function extensionality and still observes all off-view bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFill
open Objects TypedArrays DataViews Flow.Linear
open TypedArrayIndex (Snapshot Filled region converted)
open TypedArrayResize (format)
open DataViewFlow (Trace)
open ByteConversions (Column)
variable {s t u v : Bytes} {w : Witness} {le : Bool} {i : Nat} {col : Column}


def Same (s t : Bytes) := ∀ id pos, s id pos = t id pos

theorem identical (s : Bytes) : Same s s := fun _ _ => rfl

theorem same_write {a : Span} {word : Nat} (before : Same s t)
    (writes : Stores a word t u) : Same (a.write word s) u := by
  have linked : Stores a word s u :=
    ⟨writes.inside,fun id pos off => (writes.outside id pos off).trans (before id pos).symm⟩
  exact (a.stores word s).unique linked

theorem same_read (ok : Same s t) (a : Span) : a.read s = a.read t :=
  pack_congr _ (fun _ _ => ok _ _)

theorem same_value (ok : Same s t) (w : Witness) (le : Bool) (i : Nat) :
    (Snapshot.mk w le s).value i = (Snapshot.mk w le t).value i := by
  change (format w.view.element).decode ((region w le i).read s) =
    (format w.view.element).decode ((region w le i).read t)
  rw [same_read ok]

theorem same_descriptor (ok : Same s t) (w : Witness) (le : Bool) (k : Values.Number) :
    (Snapshot.mk w le s).descriptor k = (Snapshot.mk w le t).descriptor k := by
  rw [Snapshot.descriptor,Snapshot.descriptor]
  dsimp only
  cases TypedArrayIndex.locate w k <;> first | rfl | dsimp only; rw [same_value ok]

end JsProof.Test262.TypedFill
