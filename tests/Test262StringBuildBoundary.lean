import Test262StringBuild
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBuild.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem tail : accepted "assert.sameValue('x'.repeat(2),'xx');doSomething();" = false := by kernel_rfl

theorem unknown : accepted "assert.sameValue('x'.padBoth(3),' x ');" = false := by kernel_rfl

theorem free : accepted "assert.sameValue('x'.padStart(len),'x');" = false := by kernel_rfl

theorem alias : accepted "var f=String.prototype.repeat;assert.sameValue(f('x',1),'x');" = false := by kernel_rfl

theorem shadow : accepted "var String=0;assert.sameValue(String.prototype.repeat.call('x',1),'x');" = false := by kernel_rfl

theorem replace : accepted "String.prototype.padStart=42;assert.sameValue('x'.padStart(1),'x');" = false := by kernel_rfl

theorem getter : accepted "assert.sameValue('x'.concat({get toString(){return 1;}}),'x1');" = false := by kernel_rfl

theorem assign : accepted "assert.sameValue('x'.repeat(n=4),'xxxx');" = false := by kernel_rfl

theorem empty : accepted "assert.sameValue(String.prototype.repeat.call(),'');" = false := by kernel_rfl

theorem argument : accepted "assert.sameValue('t'.concat(x++),'t');" = false := by kernel_rfl

theorem line : accepted "assert.throws(RangeError,function(){return\n'x'.repeat(-1);});" = false := by kernel_rfl

theorem ctor : accepted "assert.throws(ReferenceError,function(){'x'.repeat(-1);});" = false := by kernel_rfl

theorem wrong_name : accepted "assert.sameValue('x'.repeat(1),notPresent);" = false := by kernel_rfl

theorem fresh : accepted "var f=0;var f=String.prototype.concat;assert.sameValue(f.call('a'),'a');" = false := by kernel_rfl

end JsProof.Test262.StringBuild.Boundary

#print axioms JsProof.Test262.StringBuild.Boundary.tail
#print axioms JsProof.Test262.StringBuild.Boundary.unknown
#print axioms JsProof.Test262.StringBuild.Boundary.free
#print axioms JsProof.Test262.StringBuild.Boundary.alias
#print axioms JsProof.Test262.StringBuild.Boundary.shadow
#print axioms JsProof.Test262.StringBuild.Boundary.replace
#print axioms JsProof.Test262.StringBuild.Boundary.getter
#print axioms JsProof.Test262.StringBuild.Boundary.assign
#print axioms JsProof.Test262.StringBuild.Boundary.empty
#print axioms JsProof.Test262.StringBuild.Boundary.argument
#print axioms JsProof.Test262.StringBuild.Boundary.line
#print axioms JsProof.Test262.StringBuild.Boundary.ctor
#print axioms JsProof.Test262.StringBuild.Boundary.wrong_name
#print axioms JsProof.Test262.StringBuild.Boundary.fresh
