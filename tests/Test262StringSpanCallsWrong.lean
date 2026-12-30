import Test262StringSpanCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSpanCalls.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSpanCalls.lexAll s | none
  let c ← StringSpanCalls.parse ts
  return StringSpanCalls.check c

theorem empty_separator : checked r#"if('foo'.lastIndexOf()!==3){throw new Test262Error('where'+('foo'.lastIndexOf()));}"# = some false := by kernel_rfl
theorem mistaken_swap : checked r#"var arg={valueOf:function(){return 4;}};var line='1abz';if(line.slice(arg,function(){return line.slice(0,1);}())!=='abz'){throw new Test262Error('text'+line.slice(arg,function(){return line.slice(0,1);}()));}var unused;"# = some false := by kernel_rfl
theorem wrong_offset : checked r#"if('xundefined'.lastIndexOf()!==0){throw new Test262Error('where'+('xundefined'.lastIndexOf()));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSpanCalls.Wrong.empty_separator
#print axioms JsProof.Test262.StringSpanCalls.Wrong.mistaken_swap
#print axioms JsProof.Test262.StringSpanCalls.Wrong.wrong_offset

end JsProof.Test262.StringSpanCalls.Wrong
