import ObjectStringCaseLaws
import Test262Reflexivity

/-! Controls for unconditional expansion, possessive context, code
units outside scalar pairs, and the upper bound of the table. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

namespace JsProof.Objects.Strings.Casing.Controls

theorem sharp : check .upper [0xDF] [83,83] = true := by kernel_rfl
theorem ligature : check .upper [0xFB03] [70,70,73] = true := by kernel_rfl
theorem dotted : check .lower [0x130] [105,0x307] = true := by kernel_rfl
theorem no_locale : check .upper [105] [0x130] = false := by kernel_rfl
theorem sigma : check .lower [65,0x3A3] [97,0x3C2] = true := by kernel_rfl
theorem ignored_left : check .lower [0x345,0x3A3] [0x345,0x3C3] = true := by kernel_rfl
theorem ignored_right : check .lower [65,0x3A3,0x345] [97,0x3C2,0x345] = true := by kernel_rfl
theorem across_ignored :
    check .lower [65,0x180E,0x3A3,46,66] [97,0x180E,0x3C3,46,98] = true := by kernel_rfl
theorem paired : check .lower [0xD801,0xDC00] [0xD801,0xDC28] = true := by kernel_rfl
theorem isolated : check .lower [0xD801,65,0xDC00] [0xD801,97,0xDC00] = true := by kernel_rfl
theorem last : check .upper [0xDBFF,0xDFFF] [0xDBFF,0xDFFF] = true := by kernel_rfl
theorem invalid : check .lower [0x110000] [0x110000] = false := by kernel_rfl

end JsProof.Objects.Strings.Casing.Controls



namespace JsProof.Objects.Strings.Casing.Controls
#print axioms JsProof.Objects.Strings.Casing.Controls.sharp
#print axioms JsProof.Objects.Strings.Casing.Controls.ligature
#print axioms JsProof.Objects.Strings.Casing.Controls.dotted
#print axioms JsProof.Objects.Strings.Casing.Controls.no_locale
#print axioms JsProof.Objects.Strings.Casing.Controls.sigma
#print axioms JsProof.Objects.Strings.Casing.Controls.ignored_left
#print axioms JsProof.Objects.Strings.Casing.Controls.ignored_right
#print axioms JsProof.Objects.Strings.Casing.Controls.across_ignored
#print axioms JsProof.Objects.Strings.Casing.Controls.paired
#print axioms JsProof.Objects.Strings.Casing.Controls.isolated
#print axioms JsProof.Objects.Strings.Casing.Controls.last
#print axioms JsProof.Objects.Strings.Casing.Controls.invalid
end JsProof.Objects.Strings.Casing.Controls
