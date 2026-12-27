import Test262Reflexivity
import Test262BindingCorrect
import Test262AsyncGenRead

namespace JsProof.Test262.Realm

theorem noHelperAsVariable :
    names.all (fun x => !Destructuring.Read.variableName x &&
      !AsyncGen.simple x && !Async.Scope.fresh {} x) = true := by kernel_rfl

theorem cannotConfuseAssertionHelper :
    Destructuring.Read.variableId [⟨.word "isPrimitive",false⟩] = none := by kernel_rfl

theorem cannotShadowMonitor : Destructuring.Read.variableName "assertionFailure" = false :=
  by kernel_rfl

theorem normalBinding : Destructuring.Read.variableName "itemCount" = true := by kernel_rfl

theorem noErrorAlias : names.all (fun x => !freshError x) = true := by kernel_rfl

theorem userError : freshError "MyError" = true := by kernel_rfl

end JsProof.Test262.Realm

#print axioms JsProof.Test262.Realm.excluded
#print axioms JsProof.Test262.Realm.unreserved
#print axioms JsProof.Test262.Realm.noHelperAsVariable
#print axioms JsProof.Test262.Realm.cannotConfuseAssertionHelper
#print axioms JsProof.Test262.Realm.cannotShadowMonitor
#print axioms JsProof.Test262.Realm.normalBinding
#print axioms JsProof.Test262.Realm.noErrorAlias
#print axioms JsProof.Test262.Realm.userError
