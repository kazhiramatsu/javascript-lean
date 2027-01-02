import JModelBlockAndView
import FlowBlockAbruptFile
import FlowBlockKeysFile
import FlowEvalArgumentsFile
import FlowEvalOtherRealmFile
import FlowEvalSpacingFile
import FlowEvalBuiltinFile
import FlowEvalForeignFile
import FlowEvalInheritedFile
import FlowClassRegExpMatchIteratorFile
import FlowClassRegExpExecErrorFile
import FlowClassRegExpExecArgumentsFile
import FlowClassRegExpExecReuseFile
import FlowResizeBackwardFile
import FlowResizeRestoredFile
import FlowResizePrototypeFile
import FlowResizeExhaustedFile
import FlowResizeSpanFile
import FlowResizeOffsetFile

/-!
Two realms, argument evaluation, abrupt block exits and stateful
regular expression calls. The stronger callback receipts retain a
complete trace of the observed matches and result identities.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem eval_foreign :
    EvalForeign.Pass mode src ↔ mode = false ∧
      Accepted sys s EvalForeign.lex EvalForeign.parse false src
        EvalForeignComposition.Effects := by
  rw [← EvalForeignComposition.pass_iff,accepted_iff]
  rfl

theorem eval_arguments :
    EvalArguments.Pass mode src ↔
      Accepted sys s EvalArguments.lex EvalArguments.parse mode src
        (fun p => ∃ last, EvalArgumentsComposition.Runs mode p last) := by
  rw [← EvalArgumentsComposition.pass_iff,accepted_iff]
  exact ⟨fun ⟨ts,p,last,l,r,w⟩ => ⟨ts,p,l,r,last,w⟩,
    fun ⟨ts,p,l,r,last,w⟩ => ⟨ts,p,last,l,r,w⟩⟩

theorem eval_spacing :
    EvalSpacing.Pass mode src ↔
      Accepted sys s EvalSpacing.lex EvalSpacing.parse mode src
        (fun p => ∃ last, EvalSpacingComposition.Runs mode p last) := by
  rw [← EvalSpacingComposition.pass_iff,accepted_iff]
  exact ⟨fun ⟨ts,p,last,l,r,w⟩ => ⟨ts,p,l,r,last,w⟩,
    fun ⟨ts,p,l,r,last,w⟩ => ⟨ts,p,last,l,r,w⟩⟩

theorem regexp_match_iterator :
    RegExpMatchIterator.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpMatchScan.lexCut a b) RegExpMatchIterator.parse mode src
        RegExpMatchIterator.MatchFlow.Complete := by
  rw [← RegExpMatchIterator.MatchFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_match_iterator_checked :
    RegExpMatchIterator.MatchFlow.CheckedPass mode src ↔ ∃ a b,
      Accepted sys s (RegExpMatchScan.lexCut a b) RegExpMatchIterator.parse mode src
        (fun p => ∃ t, RegExpMatchIterator.MatchFlow.Trace p t) := by
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,t,l,r,w⟩ => ⟨ts,p,l,r,t,w⟩,
    fun ⟨ts,p,l,r,t,w⟩ => ⟨ts,p,t,l,r,w⟩⟩

theorem regexp_exec_error :
    RegExpExecError.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpExecError.parse mode src
        RegExpExecError.ErrorFlow.Complete := by
  rw [← RegExpExecError.ErrorFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_exec_arguments :
    RegExpExecArguments.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpExecArguments.parse mode src
        RegExpExecArguments.CallFlow.Complete := by
  rw [← RegExpExecArguments.CallFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_exec_arguments_checked :
    RegExpExecArguments.CallFlow.CheckedPass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpExecArguments.parse mode src
        (fun p => ∃ t, RegExpExecArguments.CallFlow.Trace p [] t) := by
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,t,l,r,w⟩ => ⟨ts,p,l,r,t,w⟩,
    fun ⟨ts,p,l,r,t,w⟩ => ⟨ts,p,t,l,r,w⟩⟩

theorem regexp_exec_reuse :
    RegExpExecReuse.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpExecReuse.parse mode src
        RegExpExecReuse.ReuseFlow.Complete := by
  rw [← RegExpExecReuse.ReuseFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_exec_reuse_checked :
    RegExpExecReuse.ReuseFlow.CheckedPass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpExecReuse.parse mode src
        (fun p => ∃ t, RegExpExecReuse.ReuseFlow.Trace p [] t) := by
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,t,l,r,w⟩ => ⟨ts,p,l,r,t,w⟩,
    fun ⟨ts,p,l,r,t,w⟩ => ⟨ts,p,t,l,r,w⟩⟩

theorem typed_rab_span :
    TypedRABSpan.Staged.Pass mode src ↔
      groupedSource sys s TypedRABSpan.read TypedRABSpan.grouped mode src
        ResizeSpan.Passed := by
  rw [grouped_source_iff, ← ResizeSpan.pass_iff]
  rfl


theorem block_abrupt :
    BlockAbrupt.Pass mode src ↔
      Accepted sys s BlockAbrupt.lex BlockAbrupt.parse mode src
        BlockAbruptComposition.Observed := by
  rw [accepted_iff, ← BlockAbruptComposition.pass_iff]
  rfl

theorem block_keys :
    BlockKeys.Pass mode src ↔
      Accepted sys s BlockKeys.lex BlockKeys.parse mode src
        (BlockKeysComposition.Effects mode) := by
  rw [accepted_iff, ← BlockKeysComposition.pass_iff]
  rfl

theorem eval_other_realm :
    EvalOtherRealm.Pass mode src ↔
      Accepted sys s EvalOtherRealm.lex EvalOtherRealm.parse mode src
        (EvalOtherRealmComposition.Effects mode) := by
  rw [accepted_iff, ← EvalOtherRealmComposition.pass_iff]
  rfl

theorem eval_inherited :
    EvalInherited.Pass mode src ↔
      Accepted sys s EvalInherited.lex EvalInherited.parse mode src
        (EvalInheritedComposition.Checked mode) := by
  rw [accepted_iff, ← EvalInheritedComposition.pass_iff]
  rfl

theorem eval_builtin {profile : EvalBuiltin.Profile} :
    EvalBuiltin.Pass profile mode src ↔
      Accepted sys s EvalBuiltin.lex EvalBuiltin.parse mode src
        (EvalBuiltinComposition.Runs profile mode) := by
  rw [accepted_iff, ← EvalBuiltinComposition.pass_iff]
  rfl

theorem typed_rab_backward :
    TypedRABBackward.Pass mode src ↔
      Accepted sys s TypedRABBackward.lexAll TypedRABBackward.parse mode src
        ResizeBackward.Checked := by
  rw [accepted_iff, ← ResizeBackward.pass_iff]
  rfl

theorem typed_rab_restored :
    TypedRABRestored.Pass mode src ↔
      Accepted sys s TypedRABRestored.lexAll TypedRABRestored.parse mode src
        ResizeRestored.Checked := by
  rw [accepted_iff, ← ResizeRestored.pass_iff]
  rfl

theorem typed_rab_prototype :
    TypedRABPrototype.Pass mode src ↔
      Accepted sys s TypedRABPrototype.lexAll TypedRABPrototype.parse mode src
        ResizePrototype.Checked := by
  rw [accepted_iff, ← ResizePrototype.pass_iff]
  rfl

theorem typed_rab_exhausted :
    TypedRABExhausted.Pass mode src ↔
      Accepted sys s TypedRABExhausted.lexAll TypedRABExhausted.parse mode src
        ResizeExhausted.Checked := by
  rw [accepted_iff, ← ResizeExhausted.pass_iff]
  rfl

theorem typed_rab_offset :
    TypedRABOffset.Pass mode src ↔
      Accepted sys s TypedRABOffset.lexAll TypedRABOffset.parse mode src
        ResizeOffset.Checked := by
  rw [accepted_iff, ← ResizeOffset.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
