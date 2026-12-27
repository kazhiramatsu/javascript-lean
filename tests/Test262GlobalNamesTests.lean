import Test262GlobalNames
import Test262Reflexivity

namespace JsProof.Test262.Realm

theorem local_constructor : scriptIdentifier "Constructor" = true := by kernel_rfl

theorem reserved_intrinsics :
    scriptIdentifier "Array" = false ∧ scriptIdentifier "Object" = false ∧
    scriptIdentifier "Function" = false ∧ scriptIdentifier "Symbol" = false :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem reserved_helpers :
    scriptIdentifier "INFINITY" = false ∧ scriptIdentifier "asyncTest" = false ∧
    scriptIdentifier "Test262Error" = false := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

end JsProof.Test262.Realm

#print axioms JsProof.Test262.Realm.script_excluded
#print axioms JsProof.Test262.Realm.not_global
#print axioms JsProof.Test262.Realm.local_constructor
#print axioms JsProof.Test262.Realm.reserved_intrinsics
#print axioms JsProof.Test262.Realm.reserved_helpers
