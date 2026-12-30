import Test262StringNestedSpan
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNestedSpan.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNestedSpan.lexAll s | none
  let c ← StringNestedSpan.parse ts
  return StringNestedSpan.check c

theorem wrong_receiver : checked r#"var o=Math;o.substring=String.prototype.substring;if(o.substring(Math.PI,-3)!=='[obje'){throw new Test262Error('tag'+o.substring(Math.PI,-3));}"# = some false := by kernel_rfl
theorem wrong_result : checked r#"var arg={valueOf:function(){return 1;}};var line='4abcd';if(line.substring(arg,function(){return line.substring(0,1);}())!=='bcd'){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var unused;"# = some false := by kernel_rfl
theorem no_swap : checked r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.substring(arg,function(){return line.substring(0,1);}())!==''){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var unused;"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringNestedSpan.Wrong.wrong_receiver
#print axioms JsProof.Test262.StringNestedSpan.Wrong.wrong_result
#print axioms JsProof.Test262.StringNestedSpan.Wrong.no_swap

end JsProof.Test262.StringNestedSpan.Wrong
