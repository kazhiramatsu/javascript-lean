import JModelContexts
import FlowKeyedValidFile
import FlowKeyedValidNaN
import FlowKeyedExtrasFile
import FlowClassRegExpCoercionFile
import FlowClassRegExpBuiltFile
import FlowClassRegExpIdentityFile
import FlowClassRegExpCopyFile
import FlowTypedFromEditFile
import FlowTypedOfEditFile
import FlowTypedFromTruncateFile
import FlowTypedSetGateFile
import FlowTypedSetDetachFile

/-!
Reassemble the exact source of the keyed validation trials before
observing them. RegExp profiles share construction and cursor effects.
Typed input and transfer observations keep the post-callback state.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

open Flow (Runs)

theorem keyed_spelling {parts : List String} {body : String} {initial : Bool} :
    KeyedValid.Chunks.Spells initial parts body ↔
      IteratorFragments.Spells some initial parts body := by
  constructor
  · intro grammar
    induction grammar with
    | atom flag raw => exact .atom flag raw raw rfl
    | pair _ _ left right => exact .pair left right
  · intro grammar
    induction grammar with
    | atom flag raw item eq => cases eq; exact .atom flag raw
    | pair _ _ left right => exact .pair left right

theorem keyed_valid :
    KeyedValid.Chunks.Pass mode src ↔
      ∃ header body parts, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Runs sys (decodeChunks some true tree) s (parts,body) s) ∧
        KeyedValidComposition.File parts := by
  rw [← KeyedValidComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (keyed_spelling.trans fragments_iff.symm) Iff.rfl))

theorem keyed_valid_nan :
    KeyedValid.NanInputs.Pass mode src ↔
      Accepted sys s KeyedValid.lexAll KeyedValid.NanInputs.parse mode src
        KeyedValidComposition.Checked := by
  rw [accepted_iff,← KeyedValidComposition.nan_pass_iff]
  rfl

theorem reg_exp_coercion :
    RegExpCoercion.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpCoercion.parse mode src
        RegExpCoercion.CoerceFlow.Complete := by
  rw [← RegExpCoercion.CoerceFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_built :
    RegExpBuilt.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpBuilt.parse mode src
        RegExpBuilt.BuiltFlow.Complete := by
  rw [← RegExpBuilt.BuiltFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_identity :
    RegExpIdentity.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpIdentity.parse mode src
        RegExpIdentity.IdentityFlow.Complete := by
  rw [← RegExpIdentity.IdentityFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_copy :
    RegExpCopy.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpCopy.parse mode src
        RegExpCopy.CopyFlow.Complete := by
  rw [← RegExpCopy.CopyFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem keyed_extras {use} :
    KeyedExtras.Pass use mode src ↔
      Accepted sys s KeyedExtras.lexAll KeyedExtras.parse mode src
        (KeyedExtrasComposition.File use) := by
  rw [accepted_iff, ← KeyedExtrasComposition.pass_iff]
  rfl

theorem typed_from_edit :
    TypedFromEdit.Pass mode src ↔
      Accepted sys s TypedFromEdit.lexAll TypedFromEdit.parse mode src
        TypedFromEditComposition.Checked := by
  rw [accepted_iff, ← TypedFromEditComposition.pass_iff]
  rfl

theorem typed_of_edit :
    TypedOfEdit.Pass mode src ↔
      Accepted sys s TypedOfEdit.lexAll TypedOfEdit.parse mode src
        TypedOfEditComposition.Checked := by
  rw [accepted_iff, ← TypedOfEditComposition.pass_iff]
  rfl

theorem typed_from_truncate :
    TypedFromTruncate.Pass mode src ↔
      Accepted sys s TypedFromTruncate.lexAll TypedFromTruncate.parse mode src
        TypedFromTruncateComposition.Checked := by
  rw [accepted_iff, ← TypedFromTruncateComposition.pass_iff]
  rfl

theorem typed_set_gate :
    TypedSetGate.Pass mode src ↔
      Accepted sys s TypedSetGate.lexAll TypedSetGate.parse mode src
        TypedSetGateComposition.Checked := by
  rw [accepted_iff, ← TypedSetGateComposition.pass_iff]
  rfl

theorem typed_set_detach :
    TypedSetDetach.Pass mode src ↔
      Accepted sys s TypedSetDetach.lexAll TypedSetDetach.parse mode src
        TypedSetDetachComposition.Checked := by
  rw [accepted_iff, ← TypedSetDetachComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
