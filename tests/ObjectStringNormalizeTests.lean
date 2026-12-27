import ObjectStringNormalizeLaws
import Test262Reflexivity

/-! Standalone Unicode controls, including blocked and noncontiguous
pairs, the high Hangul boundary and Unicode 17 data additions. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace JsProof.Objects.Strings.Normalization.Controls

theorem empty_text : normalize 8 .nfkc [] = some [] := by kernel_rfl
theorem finite_depth : normalize 1 .nfd [0x212b] = none := by kernel_rfl
theorem singleton : normalize 8 .nfd [0x212b] = some [65,0x30a] := by kernel_rfl
theorem canonical_recomposition : normalize 8 .nfc [0x212b] = some [0xc5] := by kernel_rfl
theorem recursive_pair : normalize 8 .nfc [65,0x30a,0x301] = some [0x1fa] := by kernel_rfl
theorem equal_blocks : normalize 8 .nfc [65,0x305,0x301] = some [65,0x305,0x301] := by kernel_rfl
theorem smaller_passes : normalize 8 .nfc [65,0x327,0x301] = some [0xc1,0x327] := by kernel_rfl
theorem starter_boundary : normalize 8 .nfd [0x315,65,0x301] = some [0x315,65,0x301] := by kernel_rfl
theorem ordered_marks : normalize 8 .nfd [65,0x315,0x301] = some [65,0x301,0x315] := by kernel_rfl
theorem nonstarter_first : normalize 8 .nfd [0x315,0x301,65] = some [0x301,0x315,65] := by kernel_rfl
theorem excluded_composition : normalize 8 .nfc [0x959] = some [0x916,0x93c] := by kernel_rfl
theorem compatibility : normalize 8 .nfkd [0xfb03] = some [102,102,105] := by kernel_rfl
theorem retain_ligature : normalize 8 .nfd [0xfb03] = some [0xfb03] := by kernel_rfl
theorem compat_composed : normalize 8 .nfkc [0xff21,0x301] = some [0xc1] := by kernel_rfl
theorem astral_scalar : normalize 8 .nfkc [0xd835,0xdc00] = some [65] := by kernel_rfl
theorem surrogates : normalize 8 .nfc [0xd834,65,0x301,0xdbff] = some [0xd834,0xc1,0xdbff] := by kernel_rfl
theorem first_lv : normalize 8 .nfc [0x1100,0x1161] = some [0xac00] := by kernel_rfl
theorem last_lvt : normalize 8 .nfd [0xd7a3] = some [0x1112,0x1175,0x11c2] := by kernel_rfl
theorem hangul_pair : normalize 8 .nfkc [0xac00,0x11a8] = some [0xac01] := by kernel_rfl
theorem tbase : normalize 8 .nfc [0xac00,0x11a7] = some [0xac00,0x11a7] := by kernel_rfl
theorem unicode17_tag : normalize 8 .nfkc [0xa7f1] = some [83] := by kernel_rfl
theorem unicode17_order : normalize 8 .nfd [0x1acf,0x327] = some [0x327,0x1acf] := by kernel_rfl

end JsProof.Objects.Strings.Normalization.Controls

#print axioms JsProof.Objects.Strings.Normalization.Controls.empty_text
#print axioms JsProof.Objects.Strings.Normalization.Controls.finite_depth
#print axioms JsProof.Objects.Strings.Normalization.Controls.singleton
#print axioms JsProof.Objects.Strings.Normalization.Controls.canonical_recomposition
#print axioms JsProof.Objects.Strings.Normalization.Controls.recursive_pair
#print axioms JsProof.Objects.Strings.Normalization.Controls.equal_blocks
#print axioms JsProof.Objects.Strings.Normalization.Controls.smaller_passes
#print axioms JsProof.Objects.Strings.Normalization.Controls.starter_boundary
#print axioms JsProof.Objects.Strings.Normalization.Controls.ordered_marks
#print axioms JsProof.Objects.Strings.Normalization.Controls.nonstarter_first
#print axioms JsProof.Objects.Strings.Normalization.Controls.excluded_composition
#print axioms JsProof.Objects.Strings.Normalization.Controls.compatibility
#print axioms JsProof.Objects.Strings.Normalization.Controls.retain_ligature
#print axioms JsProof.Objects.Strings.Normalization.Controls.compat_composed
#print axioms JsProof.Objects.Strings.Normalization.Controls.astral_scalar
#print axioms JsProof.Objects.Strings.Normalization.Controls.surrogates
#print axioms JsProof.Objects.Strings.Normalization.Controls.first_lv
#print axioms JsProof.Objects.Strings.Normalization.Controls.last_lvt
#print axioms JsProof.Objects.Strings.Normalization.Controls.hangul_pair
#print axioms JsProof.Objects.Strings.Normalization.Controls.tbase
#print axioms JsProof.Objects.Strings.Normalization.Controls.unicode17_tag
#print axioms JsProof.Objects.Strings.Normalization.Controls.unicode17_order
