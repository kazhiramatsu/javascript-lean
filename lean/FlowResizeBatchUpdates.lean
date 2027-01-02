import FlowResizeBatchStep
import FlowSeries
import FlowLinearIsolate

/-! Sequence all updates over one memory. Physical reads and writes
are joined at precisely the same intermediate images. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedResizeComposition (snapshot snapshot_iff)
variable {xs ys : List Update}

def Updated (r : Region) (e : Element) (le : Bool) :
    Buffer → Block → List Update → Buffer → Block → Prop
  | s,b,[],u,z => Trace (snapshot e le s b) () () () ∧ s = u ∧ b = z
  | s,b,a::xs,u,z => ∃ t d, Performed r e le s b a t d ∧ Updated r e le t d xs u z

theorem updated_iff : Updated r e le s b xs t d ↔ TypedRABBatch.Updated r e le s b xs t d := by
  induction xs generalizing s b with
  | nil =>
    rw [Updated,snapshot_iff]
    exact ⟨fun ⟨ok,eq,eq'⟩ => by cases eq;cases eq';exact .stop ok,
      fun ok => by cases ok with | stop live => exact ⟨live,rfl,rfl⟩⟩
  | cons a xs ih =>
    rw [Updated]
    constructor
    · rintro ⟨_,_,one,tail⟩
      exact .next (performed_iff.mp one) (ih.mp tail)
    · intro ok
      cases ok with
      | next one tail => exact ⟨_,_,performed_iff.mpr one,ih.mpr tail⟩

theorem updates (ok : Updated r e le s b xs t d) :
    Trace (Flow.Series.compile (issue r e) xs) (memory s) () (memory t) := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing s b with
  | nil => exact Flow.Series.empty.mpr (congrArg memory ok.2.1)
  | cons a xs ih =>
    obtain ⟨_,_,one,tail⟩ := ok
    exact Flow.Series.cons.mpr ⟨_,issued one,ih tail⟩

theorem follows (ok : Updated r e le s b xs t d) (rest : Updated r e le t d ys u z) :
    Updated r e le s b (xs ++ ys) u z := by
  induction xs generalizing s b with
  | nil =>
    obtain ⟨_,rfl,rfl⟩ := ok
    exact rest
  | cons a xs ih =>
    obtain ⟨_,_,one,tail⟩ := ok
    exact ⟨_,_,one,ih tail⟩

end JsProof.Test262.ResizeBatch
