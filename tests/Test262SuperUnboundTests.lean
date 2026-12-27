import Test262SuperUnbound
import Test262Reflexivity

/-!
Independently written expression, message and restricted-production controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperUnbound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
#print axioms JsProof.Objects.SuperRef.resolved
#print axioms JsProof.Objects.SuperRef.deletion
#print axioms JsProof.Objects.SuperRef.uninitialized
#print axioms JsProof.Objects.SuperRef.key_raised
#print axioms JsProof.Objects.SuperRef.read_iff
#print axioms JsProof.Objects.SuperRef.normal_read
#print axioms JsProof.Objects.SuperRef.receiver_kept
#print axioms JsProof.Objects.SuperRef.set_iff
#print axioms JsProof.Objects.SuperRef.write_iff
#print axioms JsProof.Objects.SuperRef.put_iff
#print axioms JsProof.Objects.SuperRef.class_put
#print axioms JsProof.Objects.SuperRef.no_second_key
#print axioms JsProof.Objects.SuperRef.uninitialized_get
#print axioms JsProof.Objects.SuperRef.uninitialized_put
#print axioms JsProof.Objects.SuperRef.uninitialized_compound
#print axioms JsProof.Objects.SuperRef.uninitialized_update
#print axioms JsProof.Test262.SuperUnbound.parse
#print axioms JsProof.Test262.SuperUnbound.Program.check
#print axioms JsProof.Test262.SuperUnbound.check
#print axioms JsProof.Test262.SuperUnbound.failed
#print axioms JsProof.Test262.SuperUnbound.standard_stops
#print axioms JsProof.Test262.SuperUnbound.changed_stops
#print axioms JsProof.Test262.SuperUnbound.separate
#print axioms JsProof.Test262.SuperUnbound.check_iff
#print axioms JsProof.Test262.SuperUnbound.pass
#print axioms JsProof.Test262.SuperUnbound.alternative
#print axioms JsProof.Test262.SuperUnbound.Counterfactual.standard_pass

def sample (action cause expected body reason : String) : Bool :=
  let script := "class Base{constructor(){throw new Test262Error('" ++ cause ++ "');}}" ++
    "class Derived extends Base{constructor(){" ++ action ++ ";}}" ++
    "assert.throws(" ++ expected ++ ",()=>new Derived);"
  match lexAll script with
  | .ok ts => (parse ts).any (fun p => p.check && check p body reason)
  | .error _ => false

def probe (action : String) := sample action "different" "ReferenceError" "different"
  "Expected a ReferenceError but got a Test262Error"

theorem read : probe "return super[super()]" = true := by kernel_rfl
theorem set : probe "super[super()]=9" = true := by kernel_rfl
theorem compound : probe "super[super()]+=7" = true := by kernel_rfl
theorem post : probe "super[super()]++" = true := by kernel_rfl
theorem line : probe "super[super()]/*\n*/++" = false := by kernel_rfl
theorem restricted : probe "return\nsuper[super()]" = false := by kernel_rfl
theorem changed_message : sample "super[super()]=1" "body" "ReferenceError" "not the body"
  "Expected a ReferenceError but got a Test262Error" = false := by kernel_rfl
theorem wrong_error : sample "super[super()]=1" "body" "TypeError" "body"
  "Expected a ReferenceError but got a Test262Error" = false := by kernel_rfl
end JsProof.Test262.SuperUnbound
