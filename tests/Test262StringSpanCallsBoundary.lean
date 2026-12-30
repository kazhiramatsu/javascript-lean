import Test262StringSpanCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSpanCalls.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSpanCalls.lexAll s | return false
  return (StringSpanCalls.parse ts).isSome

theorem excluded_empty : admitted r#"if('z'.lastIndexOf('')!==1){throw new Test262Error('where'+('z'.lastIndexOf()));}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"if('x'.lastIndexOf()!==1){throw new Test262Error('where'+('x'.lastIndexOf()));}untrusted();"# = false := by kernel_rfl
theorem excluded_mixed : admitted r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.substring(arg,function(){return line.slice(0,1);}())!==''){throw new Test262Error('text'+line.slice(arg,function(){return line.slice(0,1);}()));}var unused;"# = false := by kernel_rfl
theorem excluded_free : admitted r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.slice(arg,function(){return obj.slice(0,1);}())!==''){throw new Test262Error('text'+line.slice(arg,function(){return line.slice(0,1);}()));}var unused;"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.slice(arg,function(){return line.extract(0,1);}())!==''){throw new Test262Error('text'+line.slice(arg,function(){return line.extract(0,1);}()));}var unused;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSpanCalls.Boundary.excluded_empty
#print axioms JsProof.Test262.StringSpanCalls.Boundary.excluded_suffix
#print axioms JsProof.Test262.StringSpanCalls.Boundary.excluded_mixed
#print axioms JsProof.Test262.StringSpanCalls.Boundary.excluded_free
#print axioms JsProof.Test262.StringSpanCalls.Boundary.excluded_unknown

end JsProof.Test262.StringSpanCalls.Boundary
