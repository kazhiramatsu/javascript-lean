import JModelFiles
import FlowEvalLexicalFile
import FlowLexicalInitFile
import FlowLexicalSwitchFile
import FlowAsyncEvalDefaultFile
import FlowLexicalShadowFile
import FlowClassRegExpDirectionFile
import FlowClassRegExpDirectionVarFile
import FlowClassRegExpPartsFile
import FlowTypedIterCoreFile
import FlowTypedIterPairFile
import FlowTypedGetterFile
import FlowTypedOwnKeysFile
import FlowTypedOwnResizeFile
import FlowTypedHasFile

/-!
Block scope, default initializers and typed array dispatch preserve
the source and selected mode. Both default-initializer variants use
sloppy Script inputs. The flag selects the async body.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem async_eval_default {promise : Bool} :
    AsyncEvalDefault.Pass promise src ↔
      Accepted sys s AsyncEvalDefault.lexAll (AsyncEvalDefault.parse promise) false src
        (AsyncEvalDefaultComposition.Verified promise) := by
  rw [accepted_iff, ← AsyncEvalDefaultComposition.pass_iff]
  rfl

theorem reg_exp_parts :
    RegExpParts.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpParts.parse mode src
        RegExpParts.PartsFlow.Complete := by
  rw [← RegExpParts.PartsFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem eval_lexical :
    EvalLexical.Pass mode src ↔
      Accepted sys s EvalLexical.lex EvalLexical.parse mode src
        (EvalLexicalComposition.Effects mode) := by
  rw [accepted_iff, ← EvalLexicalComposition.pass_iff]
  rfl

theorem lexical_init :
    LexicalInit.Pass mode src ↔
      Accepted sys s LexicalInit.lex LexicalInit.parse mode src
        LexicalInitComposition.Observed := by
  rw [accepted_iff, ← LexicalInitComposition.pass_iff]
  rfl

theorem lexical_switch :
    LexicalSwitch.Pass mode src ↔
      Accepted sys s LexicalSwitch.lex LexicalSwitch.parse mode src
        LexicalSwitchComposition.Observed := by
  rw [accepted_iff, ← LexicalSwitchComposition.pass_iff]
  rfl

theorem lexical_shadow :
    LexicalShadow.Pass mode src ↔
      Accepted sys s LexicalShadow.lex LexicalShadow.parse mode src
        LexicalShadowComposition.Observed := by
  rw [accepted_iff, ← LexicalShadowComposition.pass_iff]
  rfl

theorem typed_iter_core :
    TypedIterCore.Pass mode src ↔
      Accepted sys s TypedIterCore.lexAll TypedIterCore.parse mode src
        TypedIterCoreComposition.Checked := by
  rw [accepted_iff, ← TypedIterCoreComposition.pass_iff]
  rfl

theorem typed_iter_pair :
    TypedIterPair.Pass mode src ↔
      Accepted sys s TypedIterPair.lexAll TypedIterPair.parse mode src
        TypedIterCoreComposition.Checked := by
  rw [accepted_iff, ← TypedIterPairComposition.pass_iff]
  rfl

theorem typed_getter :
    TypedGetter.Pass mode src ↔
      Accepted sys s TypedGetter.lexAll TypedGetter.parse mode src
        TypedGetterComposition.Checked := by
  rw [accepted_iff, ← TypedGetterComposition.pass_iff]
  rfl

theorem typed_own_keys :
    TypedOwnKeys.Pass mode src ↔
      Accepted sys s TypedOwnKeys.lexAll TypedOwnKeys.parse mode src
        TypedOwnKeysComposition.Checked := by
  rw [accepted_iff, ← TypedOwnKeysComposition.pass_iff]
  rfl

theorem typed_own_resize :
    TypedOwnResize.Pass mode src ↔
      Accepted sys s TypedOwnResize.lexAll TypedOwnResize.parse mode src
        TypedOwnResizeComposition.Checked := by
  rw [accepted_iff, ← TypedOwnResizeComposition.pass_iff]
  rfl

theorem typed_has :
    TypedHas.Pass mode src ↔
      Accepted sys s TypedHas.lexAll TypedHas.parse mode src
        TypedHasComposition.Checked := by
  rw [accepted_iff, ← TypedHasComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
