import Test262StringNestedSpan
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNestedSpan.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNestedSpan.lexAll s | none
  let c ← StringNestedSpan.parse ts
  return StringNestedSpan.check c

theorem returned_string : checked r#"var arg={valueOf:function(){return 1;}};var line='4abcd';if(line.substring(arg,function(){return line.substring(0,1);}())!=='abc'){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var unused;"# = some true := by kernel_rfl
theorem negative_zero : checked r#"var o=Math;o.substring=String.prototype.substring;if(o.substring(Math.PI,-0)!=='[ob'){throw new Test262Error('tag'+o.substring(Math.PI,-0));}"# = some true := by kernel_rfl
theorem reverse : checked r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.substring(arg,function(){return line.substring(0,1);}())!=='abz'){throw new Test262Error('text'+line.substring(arg,function(){return line.substring(0,1);}()));}var unused;"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringNestedSpan.Ordinary.returned_string
#print axioms JsProof.Test262.StringNestedSpan.Ordinary.negative_zero
#print axioms JsProof.Test262.StringNestedSpan.Ordinary.reverse

end JsProof.Test262.StringNestedSpan.Ordinary
