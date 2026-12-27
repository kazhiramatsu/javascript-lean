import Test262DeleteRedirect
import Test262Reflexivity

/-!
Independent controls for source matching, constructor identity and diagnostics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteRedirect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2300000
#print axioms JsProof.Test262.DeleteRedirect.check
#print axioms JsProof.Test262.DeleteRedirect.standard
#print axioms JsProof.Test262.DeleteRedirect.changed
#print axioms JsProof.Test262.DeleteRedirect.constructed
#print axioms JsProof.Test262.DeleteRedirect.Constructed.key_fails
#print axioms JsProof.Test262.DeleteRedirect.Constructed.not_reference
#print axioms JsProof.Test262.DeleteRedirect.key_first
#print axioms JsProof.Test262.DeleteRedirect.standard_stops
#print axioms JsProof.Test262.DeleteRedirect.same_as_source
#print axioms JsProof.Test262.DeleteRedirect.changed_stops
#print axioms JsProof.Test262.DeleteRedirect.separate
#print axioms JsProof.Test262.DeleteRedirect.diagnostic
#print axioms JsProof.Test262.DeleteRedirect.check_shape
#print axioms JsProof.Test262.DeleteRedirect.source_heap
#print axioms JsProof.Test262.DeleteRedirect.alternative
#print axioms JsProof.Test262.DeleteRedirect.Counterfactual.standard_pass

def expected := "Expected a ReferenceError but got a Test262Error"

def source (text error : String) :=
  "class Base{constructor(){throw new Test262Error('" ++ text ++ "');}}" ++
  "class Derived extends Base{constructor(){delete super[(super(),0)];}}" ++
  "assert.throws(" ++ error ++ ",()=>new Derived);"

def accepted (code text reason : String) : Bool :=
  match Delete.lexAll code with
  | .ok ts => (Delete.parse ts).any fun p => p.both && check p text reason
  | _ => false

theorem match_source : accepted (source "entered" "ReferenceError") "entered" expected =
    true := by kernel_rfl
theorem mismatch_error : accepted (source "entered" "TypeError") "entered" expected =
    false := by kernel_rfl
theorem mismatch_body : accepted (source "entered" "ReferenceError") "other" expected =
    false := by kernel_rfl
theorem mismatch_harness : accepted (source "entered" "ReferenceError") "entered" "entered" =
    false := by kernel_rfl
theorem other_throws : accepted
    "var base=null;assert.throws(TypeError,function(){delete base.prop;});" "entered" expected =
    false := by kernel_rfl
end JsProof.Test262.DeleteRedirect
