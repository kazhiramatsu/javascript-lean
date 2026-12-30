import Test262StringNestedSpan
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNestedSpan.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringNestedSpan.lexAll s | return false
  return (StringNestedSpan.parse ts).isSome

theorem excluded_shadow : admitted r#"var arg={valueOf:function(){return 1;}};var line='4abcd';if(line.substring(arg,function(){return line.substring(0,1);}())!=='abc'){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var line;"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"var arg={valueOf:function(){return 1;}};var line='4abcd';if(line.substring(arg,function(){return arg.substring(0,1);}())!=='abc'){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var unused;"# = false := by kernel_rfl
theorem excluded_line_break : admitted r#"var arg={valueOf:function(){return 1;}};var line='4abcd';if(line.substring(arg,function(){return
line.substring(0,1);}())!=='abc'){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var unused;"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var o=Math;other.substring=String.prototype.substring;if(o.substring(Math.PI,-0)!=='[ob'){throw new Test262Error('tag'+o.substring(Math.PI,-0));}"# = false := by kernel_rfl
theorem excluded_member : admitted r#"var o=Math;o.substring=String.prototype.substring;if(o.substring(Math.E,-0)!=='[ob'){throw new Test262Error('tag'+o.substring(Math.PI,-0));}"# = false := by kernel_rfl
theorem excluded_different : admitted r#"var o=Math;o.substring=String.prototype.substring;if(o.substring(Math.PI,-2)!=='[ob'){throw new Test262Error('tag'+o.substring(Math.PI,-0));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringNestedSpan.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNestedSpan.Boundary.excluded_capture
#print axioms JsProof.Test262.StringNestedSpan.Boundary.excluded_line_break
#print axioms JsProof.Test262.StringNestedSpan.Boundary.excluded_other
#print axioms JsProof.Test262.StringNestedSpan.Boundary.excluded_member
#print axioms JsProof.Test262.StringNestedSpan.Boundary.excluded_different

end JsProof.Test262.StringNestedSpan.Boundary
