import Test262StringFlags
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFlags.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem double : accepted "assert.throws(TypeError,function(){'x'. matchAll(/K/gg);});" = false := by kernel_rfl

theorem incompatible : accepted "assert.throws(TypeError,function(){'x'. matchAll(/K/uv);});" = false := by kernel_rfl

theorem unknown : accepted "assert.throws(TypeError,function(){'x'. matchAll(/K/t);});" = false := by kernel_rfl

theorem case_mismatch : accepted "assert.throws(TypeError,function(){'x'. matchAll(/G/G);});" = false := by kernel_rfl

theorem wide : accepted "assert.throws(TypeError,function(){'x'. matchAll(/XX/i);});" = false := by kernel_rfl

theorem empty_class : accepted "assert.throws(TypeError,function(){'x'. matchAll(/[]/i);});" = false := by kernel_rfl

theorem spaced_flag : accepted "assert.throws(TypeError,function(){'x'. matchAll(/f/ i);});" = false := by kernel_rfl

theorem quoted : accepted "assert.throws(TypeError,function(){'x'. matchAll('/f/');});" = false := by kernel_rfl

theorem narrow : accepted "assert.throws(TypeError,function(){'x'. match(/j/i);});" = false := by kernel_rfl

theorem intrinsic : accepted "const RegExp=/x/g;Object.defineProperty(p,\"flags\",{value:null});assert.throws(TypeError,function(){'x'. matchAll(p);});" = false := by kernel_rfl

theorem alias : accepted "var p=/B/gi;Object.defineProperty(o,\"flags\",{value:\"Gi\"});assert.throws(TypeError,function(){'x'. matchAll(p);});" = false := by kernel_rfl

theorem duplicate_name : accepted "var p=/B/gi;Object.defineProperty(p,\"flags\",{value:\"Gi\"});assert.throws(TypeError,function(){'x'. matchAll(p);});var p=/B/gi;Object.defineProperty(p,\"flags\",{value:\"Gi\"});assert.throws(TypeError,function(){'x'. matchAll(p);});" = false := by kernel_rfl

theorem mutated : accepted "var rx=/2/gm;other[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){'x'. matchAll(rx);});" = false := by kernel_rfl

theorem undeclared : accepted "assert.throws(TypeError,function(){'x'. matchAll(rx);});" = false := by kernel_rfl

theorem unobserved : accepted "var k=/h/u;" = false := by kernel_rfl

theorem tail : accepted "assert.throws(TypeError,function(){'x'. matchAll(/B/siy);});touch();" = false := by kernel_rfl

end JsProof.Test262.StringFlags.Boundary

#print axioms JsProof.Test262.StringFlags.Boundary.double
#print axioms JsProof.Test262.StringFlags.Boundary.incompatible
#print axioms JsProof.Test262.StringFlags.Boundary.unknown
#print axioms JsProof.Test262.StringFlags.Boundary.case_mismatch
#print axioms JsProof.Test262.StringFlags.Boundary.wide
#print axioms JsProof.Test262.StringFlags.Boundary.empty_class
#print axioms JsProof.Test262.StringFlags.Boundary.spaced_flag
#print axioms JsProof.Test262.StringFlags.Boundary.quoted
#print axioms JsProof.Test262.StringFlags.Boundary.narrow
#print axioms JsProof.Test262.StringFlags.Boundary.intrinsic
#print axioms JsProof.Test262.StringFlags.Boundary.alias
#print axioms JsProof.Test262.StringFlags.Boundary.duplicate_name
#print axioms JsProof.Test262.StringFlags.Boundary.mutated
#print axioms JsProof.Test262.StringFlags.Boundary.undeclared
#print axioms JsProof.Test262.StringFlags.Boundary.unobserved
#print axioms JsProof.Test262.StringFlags.Boundary.tail
