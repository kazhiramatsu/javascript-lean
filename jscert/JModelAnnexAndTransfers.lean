import JModelContexts
import FlowAnnexEvalFile
import FlowAnnexConflictFile
import FlowAnnexBarrierFile
import FlowAnnexBindingFile
import FlowClassStringRawFile
import FlowClassStringRawGetterFile
import FlowClassStringRawAssignFile
import FlowClassStringCodesFile
import FlowClassStringCodeUnitsFile
import FlowClassStringCodeZeroFile
import FlowClassStringCodeAliasFile
import FlowClassStringCodeHooksFile
import FlowClassStringCodeGetterFile
import FlowTypedSetSlotsFile
import FlowTypedSetPrimitiveFile
import FlowTypedSetBigIntFile
import FlowTypedSetWidthFile
import FlowTypedSetContentFile
import FlowTypedSetOffsetFile
import FlowTypedSetCoerceFile

/-!
The Annex B observations retain the non-strict Script restriction. Raw
string lookups, code units and typed transfers use the original source
and the complete result of their effectful computations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem annex_eval :
    AnnexEval.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexEval.lex AnnexEval.parse mode src AnnexEvalComposition.Observed := by
  rw [accepted_iff, ← AnnexEvalComposition.pass_iff]
  rfl

theorem annex_conflict :
    AnnexConflict.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexConflict.lex AnnexConflict.parse mode src AnnexConflictComposition.Observed := by
  rw [accepted_iff, ← AnnexConflictComposition.pass_iff]
  rfl

theorem annex_barrier :
    AnnexBarrier.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexBarrier.lex AnnexBarrier.parse mode src AnnexBarrierComposition.Observed := by
  rw [accepted_iff, ← AnnexBarrierComposition.pass_iff]
  rfl

theorem annex_binding :
    AnnexBinding.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexBinding.lex AnnexBinding.parse mode src AnnexBindingComposition.Observed := by
  rw [accepted_iff, ← AnnexBindingComposition.pass_iff]
  rfl

theorem string_raw :
    StringRaw.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringRaw.parse mode src
        StringRaw.RawFlow.Complete := by
  rw [← StringRaw.RawFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_raw_getter :
    StringRawGetter.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringRawGetter.parse mode src
        StringRawGetter.GetterFlow.Complete := by
  rw [← StringRawGetter.GetterFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_raw_assign :
    StringRawAssign.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) StringRawAssign.parse mode src
        StringRawAssign.AssignFlow.Complete := by
  rw [← StringRawAssign.AssignFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_codes :
    StringCodes.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringCodes.parse mode src
        StringCodes.CodesFlow.Complete := by
  rw [← StringCodes.CodesFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_code_units :
    StringCodeUnits.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringCodeUnits.parse mode src
        StringCodeUnits.UnitsFlow.Complete := by
  rw [← StringCodeUnits.UnitsFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_code_zero :
    StringCodeZero.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCodeScan.lexCut a b) StringCodeZero.parse mode src
        StringCodeZero.ZeroFlow.Complete := by
  rw [← StringCodeZero.ZeroFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_code_alias :
    StringCodeAlias.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringCodeAlias.parse mode src
        StringCodeAlias.AliasFlow.Complete := by
  rw [← StringCodeAlias.AliasFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_code_hooks :
    StringCodeHooks.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCodeScan.lexCut a b) StringCodeHooks.parse mode src
        StringCodeHooks.HookFlow.Complete := by
  rw [← StringCodeHooks.HookFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_code_getter :
    StringCodeGetter.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringCodeGetter.parse mode src
        StringCodeGetter.GetterFlow.Complete := by
  rw [← StringCodeGetter.GetterFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

/-- Execute the same fragment decoder as the calendar program. The
parser must group its exact output, and reassembling its source must
reproduce the entire body after removing the authenticated header. -/
def groupedSource {I P : Type} (sys : Flow.System W Q R) (s : W)
    (read : String → Option I) (group : List I → Option P)
    (mode : Bool) (src : String) (observed : P → Prop) : Prop :=
  ∃ pre body tree, src = script mode (pre ++ body) ∧ headerGrammar pre = true ∧
    Flow.wp sys (decodeChunks read true tree)
      (fun result t => t = s ∧ result.2 = body ∧
        ∃ p, group result.1 = some p ∧ observed p) s

theorem grouped_source_iff {I P : Type} {read : String → Option I} {group : List I → Option P}
    {observed : P → Prop} :
    groupedSource sys s read group mode src observed ↔
      ∃ pre body items p, src = script mode (pre ++ body) ∧ headerOK pre = true ∧
        IteratorFragments.Spells read true items body ∧ group items = some p ∧ observed p := by
  constructor
  · rintro ⟨pre,body,tree,eq,h,⟨items,text⟩,t,ran,_,same,p,parsed,result⟩
    change text = body at same
    subst body
    exact ⟨pre,text,items,p,eq,(headerOK_eq pre).trans h,(decoded ran).1,parsed,result⟩
  · rintro ⟨pre,body,items,p,eq,h,spell,parsed,result⟩
    obtain ⟨tree,ran⟩ := decoder_complete (sys := sys) (s := s) spell
    exact ⟨pre,body,tree,eq,(headerOK_eq pre).symm.trans h,
      (items,body),s,ran,rfl,rfl,p,parsed,result⟩

theorem typed_set_offset :
    TypedSetOffset.Staged.Pass mode src ↔
      groupedSource sys s TypedSetOffset.read TypedSetOffset.grouped mode src
        TypedSetOffsetComposition.Checked := by
  rw [grouped_source_iff, ← TypedSetOffsetComposition.pass_iff]
  rfl

theorem typed_set_slots :
    TypedSetSlots.Pass mode src ↔
      Accepted sys s TypedSetSlots.lexAll TypedSetSlots.parse mode src
        TypedSetSlotsComposition.Checked := by
  rw [accepted_iff, ← TypedSetSlotsComposition.pass_iff]
  rfl

theorem typed_set_primitive :
    TypedSetPrimitive.Pass mode src ↔
      Accepted sys s TypedSetPrimitive.lexAll TypedSetPrimitive.parse mode src
        TypedSetPrimitiveComposition.Checked := by
  rw [accepted_iff, ← TypedSetPrimitiveComposition.pass_iff]
  rfl

theorem typed_set_big_int :
    TypedSetBigInt.Pass mode src ↔
      Accepted sys s TypedSetBigInt.lexAll TypedSetBigInt.parse mode src
        TypedSetBigIntComposition.Checked := by
  rw [accepted_iff, ← TypedSetBigIntComposition.pass_iff]
  rfl

theorem typed_set_width :
    TypedSetWidth.Pass mode src ↔
      Accepted sys s TypedSetWidth.lexAll TypedSetWidth.parse mode src
        TypedSetWidthComposition.Checked := by
  rw [accepted_iff, ← TypedSetWidthComposition.pass_iff]
  rfl

theorem typed_set_content :
    TypedSetContent.Pass mode src ↔
      Accepted sys s TypedSetContent.lexAll TypedSetContent.parse mode src
        TypedSetContentComposition.Checked := by
  rw [accepted_iff, ← TypedSetContentComposition.pass_iff]
  rfl

theorem typed_set_coerce :
    TypedSetCoerce.Pass mode src ↔
      Accepted sys s TypedSetCoerce.lexAll TypedSetCoerce.parse mode src
        TypedSetCoerceComposition.Checked := by
  rw [accepted_iff, ← TypedSetCoerceComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
