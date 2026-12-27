import Test262StringCalls
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCalls.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem misleading : accepted "if(\"a\".charAt(0)!==\"a\"){throw new Test262Error(\"msg\"+x());}" = false := by kernel_rfl

theorem shadow : accepted "var String=\"a\"; if(String.charAt(0)!==\"a\"){throw new Test262Error(\"shadow\");}" = false := by kernel_rfl

theorem unbound : accepted "if(\"a\".charAt(u)!==\"a\"){throw new Test262Error(\"who\");}" = false := by kernel_rfl

theorem tdz : accepted "if(\"a\".charAt(u)!==\"a\"){throw new Test262Error(\"who\");} let u;" = false := by kernel_rfl

theorem rebind : accepted "var s=\"a\"; var s=\"b\"; assert.sameValue(s.charAt(0),\"b\");" = false := by kernel_rfl

theorem wrong_method : accepted "var p=new Boolean; p.slice=String.prototype.substring; assert.sameValue(p.slice(2),\"lse\");" = false := by kernel_rfl

theorem unsupported_ctor : accepted "var p=new Date(); p.slice=String.prototype.slice; assert.sameValue(p.slice(2),\"\");" = false := by kernel_rfl

theorem array_length : accepted "var p=new Array(42);p.substring=String.prototype.substring;assert.sameValue(p.substring(0,1),\",\");" = false := by kernel_rfl

theorem dynamic_iife : accepted "assert.sameValue(\"a\".charAt(function(){return compute();}()),\"a\");" = false := by kernel_rfl

theorem return_line : accepted "assert.sameValue(\"a\".charAt(function(){return\n1;}()),\"a\");" = false := by kernel_rfl

theorem new_target : accepted "if (new String.charAt(0) !== \"x\") {throw new Test262Error(\"bad\");}" = false := by kernel_rfl

theorem getter : accepted "var p={get toString(){return x;}};p.slice=String.prototype.slice;assert.sameValue(p.slice(),\"\");" = false := by kernel_rfl

theorem comparison : accepted "if (\"a\".indexOf(\"a\") != 0) { throw new Test262Error(\"loose\"); }" = false := by kernel_rfl

theorem suffix : accepted "assert.sameValue(\"a\".indexOf(\"a\"),0); hidden();" = false := by kernel_rfl

end JsProof.Test262.StringCalls.Boundary

#print axioms JsProof.Test262.StringCalls.Boundary.misleading
#print axioms JsProof.Test262.StringCalls.Boundary.shadow
#print axioms JsProof.Test262.StringCalls.Boundary.unbound
#print axioms JsProof.Test262.StringCalls.Boundary.tdz
#print axioms JsProof.Test262.StringCalls.Boundary.rebind
#print axioms JsProof.Test262.StringCalls.Boundary.wrong_method
#print axioms JsProof.Test262.StringCalls.Boundary.unsupported_ctor
#print axioms JsProof.Test262.StringCalls.Boundary.array_length
#print axioms JsProof.Test262.StringCalls.Boundary.dynamic_iife
#print axioms JsProof.Test262.StringCalls.Boundary.return_line
#print axioms JsProof.Test262.StringCalls.Boundary.new_target
#print axioms JsProof.Test262.StringCalls.Boundary.getter
#print axioms JsProof.Test262.StringCalls.Boundary.comparison
#print axioms JsProof.Test262.StringCalls.Boundary.suffix
