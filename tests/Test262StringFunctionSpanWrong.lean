import Test262StringFunctionSpan
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFunctionSpan.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringFunctionSpan.lexAll s | none
  let c ← StringFunctionSpan.parse ts
  return StringFunctionSpan.check c

theorem wrong_value : checked r#"sample.valueOf=function(){return 'cat'}; Function.prototype.substring=String.prototype.substring; if(sample.substring(null,Function()) !== 'cat'){throw new Test262Error('observed '+ sample.substring(null,Function()));} function sample(){};"# = some false := by kernel_rfl
theorem width_lost : checked r#"sample.valueOf=function(){return 'abc'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,1).length) !== 'abc'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,1).length));} function sample(){};"# = some false := by kernel_rfl
theorem forced_full : checked r#"sample.valueOf=function(){return 'xy'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,5).length) !== 'x'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,5).length));} function sample(){};"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringFunctionSpan.Wrong.wrong_value
#print axioms JsProof.Test262.StringFunctionSpan.Wrong.width_lost
#print axioms JsProof.Test262.StringFunctionSpan.Wrong.forced_full

end JsProof.Test262.StringFunctionSpan.Wrong
