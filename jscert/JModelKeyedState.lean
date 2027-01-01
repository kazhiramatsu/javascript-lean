import JModelFiles
import FlowKeyedBrandFile
import FlowKeyedTableFile
import FlowTypedArrayBigConversionFile
import FlowTypedArrayConversionFile
import FlowClassRegExpModifierFile
import FlowClassRegExpModifierPartsFile

/-!
Keyed collections expose the actual table state. Typed reads retain
all byte conversion rows and the chosen helper. Scoped regular
expression modifiers keep their separate lexical entry points.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem typed_conversion {helper} :
    TypedArrayConversion.Pass helper mode src ↔ ∃ a b,
      Accepted sys s (TypedArrayConversionScan.lexCut a b) TypedArrayConversion.parse mode src
        (fun p => ∃ t, ByteConversions.Parsed helper t ∧ TypedArrayConversionComposition.Checked p t) := by
  rw [← TypedArrayConversionComposition.pass_iff]
  refine exists_congr (fun a => exists_congr (fun b => ?_))
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,t,uses,lex,parse,done⟩
    exact ⟨ts,p,lex,parse,t,uses,done⟩
  · rintro ⟨ts,p,lex,parse,t,uses,done⟩
    exact ⟨ts,p,t,uses,lex,parse,done⟩

theorem typed_big_conversion :
    TypedArrayBigConversion.Pass mode src ↔ ∃ a b,
      Accepted sys s (BigIntScan.lexCut a b) TypedArrayBigConversion.parse mode src
        TypedArrayBigConversionComposition.Verified := by
  rw [← TypedArrayBigConversionComposition.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_modifier :
    RegExpModifier.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpModifier.parse mode src
        RegExpModifier.ModifierFlow.Complete := by
  rw [← RegExpModifier.ModifierFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_modifier_parts :
    RegExpModifierParts.Pass mode src ↔ ∃ ss,
      Accepted sys s (RegExpModifierParts.lex ss) RegExpModifier.parse mode src
        RegExpModifier.ModifierFlow.Complete := by
  rw [← RegExpModifier.ModifierFlow.parts_iff]
  exact exists_congr (fun ss => accepted_iff.symm)

theorem keyed_brand :
    KeyedBrand.Pass mode src ↔
      Accepted sys s KeyedBrand.lexAll KeyedBrand.parse mode src
        KeyedBrandComposition.File := by
  rw [accepted_iff, ← KeyedBrandComposition.pass_iff]
  rfl

theorem keyed_table :
    KeyedTable.Pass mode src ↔
      Accepted sys s KeyedTable.lexAll KeyedTable.parse mode src
        (fun p => ∃ t, KeyedTableComposition.File p t) := by
  rw [← KeyedTableComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files
