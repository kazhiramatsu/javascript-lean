import ObjectRegExpLegacySnapshot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace JsProof.Objects.RegExpLegacySnapshot.Tests
open RegExpLegacyAccess (Convert)

def cast : Convert Unit := fun h _ => (.typeError,h)
def a : Result := ⟨true,fun _ => [97]⟩
def b : Result := ⟨true,fun _ => [98]⟩
def disabled : Result := ⟨false,fun _ => [97]⟩

theorem optional : Preserved cast a := preserved cast a
theorem absent : Preserved cast disabled := preserved cast disabled
theorem changed : compare cast (Column.first.label true) (updated a b) = none := by kernel_rfl
theorem unread : compare cast (Column.source.label true) (updated a b) =
    some (updated a b) := by kernel_rfl
theorem unchanged :
    compare cast (Column.left.label true) (saved a) = some (saved a) := by kernel_rfl
theorem wrong_receiver :
    RegExpLegacyAccess.read owner (.field .left false) (.object recordId) (saved a) =
      (.typeError,saved a) := by kernel_rfl
theorem missing_record :
    compare cast (Column.first.label true) (globals a) = none := by kernel_rfl
theorem ordered : keys =
  [[115,111,117,114,99,101],[36,96],[36,39],[36,38],[36,49],[36,50]] := by kernel_rfl

#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.optional
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.absent
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.changed
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.unread
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.unchanged
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.wrong_receiver
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.missing_record
#print axioms JsProof.Objects.RegExpLegacySnapshot.Tests.ordered

end JsProof.Objects.RegExpLegacySnapshot.Tests
