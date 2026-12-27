import ObjectStringCaseChecked
import RegExpPropertyData0
import RegExpPropertyData1

/-! The casing and property escape profiles independently obtain
identical Cased and Case_Ignorable trees from the pinned Unicode data. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
namespace JsProof.Objects.Strings.Casing.Controls
open JsProof.RegExp.Property.UCD

theorem sameCased : item8.names = ["Cased"] ∧ item8.table = unicode.cased := ⟨rfl,rfl⟩
theorem sameIgnored : item7.names = ["Case_Ignorable","CI"] ∧ item7.table = unicode.ignorable :=
  ⟨rfl,rfl⟩

#print axioms JsProof.Objects.Strings.Casing.Controls.sameCased
#print axioms JsProof.Objects.Strings.Casing.Controls.sameIgnored
end JsProof.Objects.Strings.Casing.Controls
