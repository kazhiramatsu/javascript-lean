import Test262ClassSpecial
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSpecial
open Values Objects
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassSpecial.parse
#print axioms JsProof.Test262.ClassSpecial.Program.both
#print axioms JsProof.Test262.ClassSpecial.Program.helpers
#print axioms JsProof.Test262.ClassSpecial.valid_declaration
#print axioms JsProof.Test262.ClassSpecial.projection
#print axioms JsProof.Test262.ClassSpecial.shape
#print axioms JsProof.Test262.ClassSpecial.allocated
#print axioms JsProof.Test262.ClassSpecial.evaluated
#print axioms JsProof.Test262.ClassSpecial.Shape.distinct
#print axioms JsProof.Test262.ClassSpecial.accept_iff
#print axioms JsProof.Test262.ClassSpecial.Passed.helper
#print axioms JsProof.Test262.ClassSpecial.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def property (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.helpers
  | _ => false

def instanceCase (generator same probe : String) :=
  "class C{async " ++ generator ++ "prototype(){}}" ++
  "assert(C.prototype.hasOwnProperty('prototype'));" ++
  "assert." ++ same ++ "(C.prototype.prototype,C.prototype);" ++ probe

def descriptor (enumerable : String) :=
  "verifyProperty(C.prototype,'prototype',{writable:true,enumerable:" ++
  enumerable ++ ",configurable:true});"

def constructorCase (expected : String) :=
  "var C=class{static async*constructor(){}constructor(){}};" ++
  "assert." ++ expected ++ "(C.constructor,C.prototype.constructor);"

theorem async_ctor : accepted (constructorCase "notSameValue") = true := by kernel_rfl
theorem separation : accepted (constructorCase "sameValue") = false := by kernel_rfl
theorem private_valid : accepted "class C{static async #prototype(){} }" = true := by kernel_rfl
theorem private_gen : accepted "var C=class{static async*#prototype(){}};" = true := by kernel_rfl
theorem private_split : accepted "class C{static async # prototype(){}}" = false := by kernel_rfl
theorem rejected_name : accepted "class C{static async prototype(){}}" = false := by kernel_rfl
theorem no_asi : accepted "class C{static async\n#prototype(){}}" = false := by kernel_rfl
theorem no_arrow : accepted "class C{async constructor(){}}" = false := by kernel_rfl
theorem via_helper : property (instanceCase "*" "notSameValue" (descriptor "false")) = true :=
    by kernel_rfl
theorem wrong_property : property (instanceCase "" "notSameValue" (descriptor "true")) = false :=
    by kernel_rfl
theorem no_helper : accepted (instanceCase "" "notSameValue" (descriptor "false")) = false :=
    by kernel_rfl
theorem helper_only : property (constructorCase "notSameValue") = false := by kernel_rfl
end JsProof.Test262.ClassSpecial
