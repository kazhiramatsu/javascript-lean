import Test262StringSpanCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSpanCalls.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSpanCalls.lexAll s | none
  let c ← StringSpanCalls.parse ts
  return StringSpanCalls.check c

theorem omitted : checked r#"if('zundefined'.lastIndexOf()!==1){throw new Test262Error('where'+('zundefined'.lastIndexOf()));}"# = some true := by kernel_rfl
theorem reversed : checked r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.slice(arg,function(){return line.slice(0,1);}())!==''){throw new Test262Error('text'+line.slice(arg,function(){return line.slice(0,1);}()));}var unused;"# = some true := by kernel_rfl
theorem mixed : checked r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.slice(arg,function(){return line.substring(0,1);}())!==''){throw new Test262Error('text'+line.slice(arg,function(){return line.substring(0,1);}()));}var unused;"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSpanCalls.Ordinary.omitted
#print axioms JsProof.Test262.StringSpanCalls.Ordinary.reversed
#print axioms JsProof.Test262.StringSpanCalls.Ordinary.mixed

end JsProof.Test262.StringSpanCalls.Ordinary
