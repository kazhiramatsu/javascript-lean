import Test262StringMethodProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodProbe.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringMethodProbe.lexAll s | none
  let c ← StringMethodProbe.parse ts
  return StringMethodProbe.check c

theorem wrong_count : checked r#"if(!(String.prototype.includes.hasOwnProperty('length'))){throw new Test262Error('missing'+String.prototype.includes.hasOwnProperty('length'));}if(String.prototype.includes.length!==2){throw new Test262Error('count'+String.prototype.includes.length);}verifyProperty(String.prototype.includes,'length',{writable:false,enumerable:false,configurable:true,});"# = some false := by kernel_rfl
theorem writable : checked r#"assert(String.prototype.match.hasOwnProperty('length'));assert.sameValue(String.prototype.match.length,1);verifyProperty(String.prototype.match,'length',{writable:true,enumerable:false,configurable:true,});"# = some false := by kernel_rfl
theorem frozen : checked r#"assert(String.prototype.match.hasOwnProperty('length'));assert.sameValue(String.prototype.match.length,1);verifyProperty(String.prototype.match,'length',{writable:false,enumerable:false,configurable:false,});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringMethodProbe.Wrong.wrong_count
#print axioms JsProof.Test262.StringMethodProbe.Wrong.writable
#print axioms JsProof.Test262.StringMethodProbe.Wrong.frozen

end JsProof.Test262.StringMethodProbe.Wrong
