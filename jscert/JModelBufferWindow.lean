import JModelFiles
import FlowBufferSliceFile
import FlowBufferMoveFile
import FlowClassRegExpArrayFile

/-!
Keep the backing stores during transfer and species selection, and
compare each regular expression match against its expected array.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem reg_exp_array :
    RegExpArray.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpArray.parse mode src
        RegExpArray.ArrayFlow.Complete := by
  rw [← RegExpArray.ArrayFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem buffer_slice :
    BufferSlice.Pass mode src ↔
      Accepted sys s BufferSlice.lex BufferSlice.parse mode src
        BufferSliceComposition.File := by
  rw [accepted_iff, ← BufferSliceComposition.pass_iff]
  rfl

theorem buffer_move :
    BufferMove.Pass mode src ↔
      Accepted sys s BufferMove.lex BufferMove.parse mode src
        BufferMoveComposition.File := by
  rw [accepted_iff, ← BufferMoveComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
