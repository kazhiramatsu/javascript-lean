import Test262TypedRABOriginRead
import Test262TypedRABBatchSteps
import Test262IteratorResizeEditSemantics

/-!
The writer is the sole extra tracking view of the entire source.
Its increasing indices receive i+1 via MayNeedBigInt. Any subsequent
growth introduces fresh zero bytes until explicitly written.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open ForOf.Resize (scalar conversion)
open DataViews (Bytes Stores)

open Resizable (Block)
open IteratorResize (Region Buffer Image Name)
open IteratorResizeEdit (Packet pack)
open ForOf.Resize (load observed number_of_scalar)

open IteratorRegrow (Views)
open IteratorResize (extent owner)
open IteratorStable (Setup)
open IteratorResizeEdit (unpackCells)
open TypedRABBatch (perform Update Updated)

def full : Region := ⟨0,none⟩
def loads (n : Nat) := (List.range n).map (fun i => Update.put i (i+1))

def edit (s : Buffer) : Edit → Option Buffer
  | .write n => if n ≤ 8 then perform full s (loads n) else none
  | .resize n => if n ≤ 8 then some (s.after n) else none

inductive Edited (s : Buffer) (e : Element) (le : Bool) (b : Block) :
    Edit → Buffer → Block → Prop where
  | write : Updated full e le s b (loads n) t d → Edited s e le b (.write n) t d
  | resize : Resizable.Resize 0 b (n*e.bytes) true (true,d) →
      Edited s e le b (.resize n) (s.after n) d

theorem edited {s t : Buffer} {e : Element} {le : Bool} {b : Block} {a : Edit}
    (image : Image e le s b) (ok : edit s a = some t) :
    ∃ d, Edited s e le b a t d ∧ Image e le t d := by
  cases a with
  | write n =>
    rw [edit] at ok
    split at ok
    · obtain ⟨d,changed,final⟩ := TypedRABBatch.performed image ok
      exact ⟨d,.write changed,final⟩
    · cases ok
  | resize n =>
    rw [edit] at ok
    split at ok
    · next small =>
      cases ok
      obtain ⟨d,resized,final⟩ := image.change small
      exact ⟨d,.resize resized,final⟩
    · cases ok
end JsProof.Test262.TypedRABOrigin
