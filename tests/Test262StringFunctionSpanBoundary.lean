import Test262StringFunctionSpan
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFunctionSpan.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringFunctionSpan.lexAll s | return false
  return (StringFunctionSpan.parse ts).isSome

theorem excluded_nonempty : admitted r#"sample.valueOf=function(){return '123'}; Function.prototype.substring=String.prototype.substring; if(sample.substring(null,Function('return 3')) !== ''){throw new Test262Error('observed '+ sample.substring(null,Function()));} function sample(){};"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"Function.valueOf=function(){return '123'}; Function.prototype.substring=String.prototype.substring; if(Function.substring(null,Function()) !== ''){throw new Test262Error('observed '+ Function.substring(null,Function()));} function Function(){};"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"sample.valueOf=function(){return '123'}; Object.prototype.substring=String.prototype.substring; if(sample.substring(null,Function()) !== ''){throw new Test262Error('observed '+ sample.substring(null,Function()));} function sample(){};"# = false := by kernel_rfl
theorem excluded_detached : admitted r#"sample.valueOf=function(){return 'word'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(other.slice(null,Function().slice(sample,1).length) !== 'w'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,1).length));} function sample(){};"# = false := by kernel_rfl
theorem excluded_alternate : admitted r#"sample.valueOf=function(){return 'word'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,0).length) !== 'w'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,1).length));} function sample(){};"# = false := by kernel_rfl
theorem excluded_shift : admitted r#"sample.valueOf=function(){return 'word'}; sample.toString=function(){return this;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,1).length) !== 'w'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,1).length));} function sample(){};"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"sample.valueOf=function(){return
'word'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,1).length) !== 'w'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,1).length));} function sample(){};"# = false := by kernel_rfl
theorem excluded_declaration : admitted r#"sample.valueOf=function(){return '123'}; Function.prototype.substring=String.prototype.substring; if(sample.substring(null,Function()) !== ''){throw new Test262Error('observed '+ sample.substring(null,Function()));} function changed(){};"# = false := by kernel_rfl
theorem excluded_width : admitted r#"sample.valueOf=function(){return 'abc'}; sample.toString=function(){return sample;}; Function.prototype.slice=String.prototype.slice; if(sample.slice(null,Function().slice(sample,9).length) !== 'abc'){throw new Test262Error('observed '+ sample.slice(null,Function().slice(sample,9).length));} function sample(){};"# = false := by kernel_rfl
theorem excluded_eval : admitted r#"sample.valueOf=function(){return '123'}; Function.prototype.substring=String.prototype.substring; if(sample.substring(null,eval('5')) !== ''){throw new Test262Error('observed '+ sample.substring(null,Function()));} function sample(){};"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_nonempty
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_detached
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_alternate
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_shift
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_declaration
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_width
#print axioms JsProof.Test262.StringFunctionSpan.Boundary.excluded_eval

end JsProof.Test262.StringFunctionSpan.Boundary
