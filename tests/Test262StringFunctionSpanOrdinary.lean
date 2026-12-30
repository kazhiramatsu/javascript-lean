import Test262StringFunctionSpan
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFunctionSpan.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringFunctionSpan.lexAll s | none
  let c ← StringFunctionSpan.parse ts
  return StringFunctionSpan.check c

theorem native_or_source : checked r#"sample.valueOf=function(){return '123'}; Function.prototype.substring=String.prototype.substring; if(sample.substring(null,Function()) !== ''){throw new Test262Error('observed '+ sample.substring(null,Function()));} function sample(){};"# = some true := by kernel_rfl
theorem nested_width : checked r#"sample.valueOf=function(){return 'word'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,1).length) !== 'w'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,1).length));} function sample(){};"# = some true := by kernel_rfl
theorem clamped : checked r#"sample.valueOf=function(){return 'cat'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,8).length) !== 'cat'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,8).length));} function sample(){};"# = some true := by kernel_rfl
theorem zero : checked r#"sample.valueOf=function(){return 'abc'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,0).length) !== ''){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,0).length));} function sample(){};"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringFunctionSpan.Ordinary.native_or_source
#print axioms JsProof.Test262.StringFunctionSpan.Ordinary.nested_width
#print axioms JsProof.Test262.StringFunctionSpan.Ordinary.clamped
#print axioms JsProof.Test262.StringFunctionSpan.Ordinary.zero

end JsProof.Test262.StringFunctionSpan.Ordinary
