import Test262StringGlobal
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGlobal.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_receiver : accepted "var toString = function () {return 'green';};var result=String({}); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='green'){throw new Test262Error('text '+result);}" = false := by kernel_rfl

theorem excluded_function_name : accepted "var toString = function recur() {return 'green';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='green'){throw new Test262Error('text '+result);}" = false := by kernel_rfl

theorem excluded_hoisted : accepted "var toString = function () {return\n'green';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='green'){throw new Test262Error('text '+result);}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var toString = function () {return 'green';};var String=String(this); if(typeof String!=='string'){throw new Test262Error('kind '+typeof String);} if(String!=='green'){throw new Test262Error('text '+String);}" = false := by kernel_rfl

theorem excluded_missing : accepted "toString = function () {return 'green';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='green'){throw new Test262Error('text '+result);}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var toString = function () {return 'green';};var toString=String(this); if(typeof toString!=='string'){throw new Test262Error('kind '+typeof toString);} if(toString!=='green'){throw new Test262Error('text '+toString);}" = false := by kernel_rfl

theorem excluded_extra : accepted "var toString = function () {return 'green';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='green'){throw new Test262Error('text '+result);}result.toString();" = false := by kernel_rfl

end JsProof.Test262.StringGlobal.Boundary

#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_receiver
#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_function_name
#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_hoisted
#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_missing
#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringGlobal.Boundary.excluded_extra
