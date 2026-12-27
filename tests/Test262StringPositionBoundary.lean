import Test262StringPosition
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPosition.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "let String = \"abc\"; assert.sameValue(String.at(1),\"b\");" = false := by kernel_rfl

theorem duplicate : accepted "var s=\"abc\"; var s=\"x\"; assert.sameValue(s.at(0),\"x\");" = false := by kernel_rfl

theorem early : accepted "assert.sameValue(s.at(0),\"x\"); let s=\"xyz\";" = false := by kernel_rfl

theorem unbound : accepted "let f=String.prototype.at; assert.throws(TypeError, function(){ f(0); });" = false := by kernel_rfl

theorem call_value : accepted "let s=\"abc\"; assert.sameValue(s.call(0),\"a\");" = false := by kernel_rfl

theorem unsupported : accepted "assert.sameValue(\"abc\".endsWith(\"a\"),false);" = false := by kernel_rfl

theorem duplicate_hook : accepted "assert.sameValue(\"abc\".charAt({valueOf(){return 0;},valueOf(){return 1;}}),\"b\");" = false := by kernel_rfl

theorem immutable : accepted "const n=0; let p={valueOf(){n++;return 1;}}; assert.sameValue(\"abc\".at(p),\"b\");" = false := by kernel_rfl

theorem postfixBreak : accepted "let n=0; let p={valueOf(){n\n++;return 1;}}; assert.sameValue(\"abc\".at(p),\"b\");" = false := by kernel_rfl

theorem throw_line : accepted "let p={valueOf(){throw/*\n*/new Test262Error();}}; assert.throws(Test262Error,()=>{\"abc\".at(p);});" = false := by kernel_rfl

theorem return_line : accepted "let p={valueOf(){return\r\n1;}}; assert.sameValue(\"abc\".at(p),\"b\");" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue(\"abc\".at(0),\"a\"); danger();" = false := by kernel_rfl

theorem missing_semi : accepted "let p={valueOf(){return 1;}} assert.sameValue(\"abc\".at(p),\"b\");" = false := by kernel_rfl

end JsProof.Test262.StringPosition.Boundary

#print axioms JsProof.Test262.StringPosition.Boundary.shadow
#print axioms JsProof.Test262.StringPosition.Boundary.duplicate
#print axioms JsProof.Test262.StringPosition.Boundary.early
#print axioms JsProof.Test262.StringPosition.Boundary.unbound
#print axioms JsProof.Test262.StringPosition.Boundary.call_value
#print axioms JsProof.Test262.StringPosition.Boundary.unsupported
#print axioms JsProof.Test262.StringPosition.Boundary.duplicate_hook
#print axioms JsProof.Test262.StringPosition.Boundary.immutable
#print axioms JsProof.Test262.StringPosition.Boundary.postfixBreak
#print axioms JsProof.Test262.StringPosition.Boundary.throw_line
#print axioms JsProof.Test262.StringPosition.Boundary.return_line
#print axioms JsProof.Test262.StringPosition.Boundary.tail
#print axioms JsProof.Test262.StringPosition.Boundary.missing_semi
