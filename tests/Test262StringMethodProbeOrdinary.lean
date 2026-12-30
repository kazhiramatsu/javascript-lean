import Test262StringMethodProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodProbe.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringMethodProbe.lexAll s | none
  let c ← StringMethodProbe.parse ts
  return StringMethodProbe.check c

theorem guarded_slice : checked r#"if(!(String.prototype.slice.hasOwnProperty('length'))){throw new Test262Error('missing'+String.prototype.slice.hasOwnProperty('length'));}if(String.prototype.slice.length!==2){throw new Test262Error('count'+String.prototype.slice.length);}verifyProperty(String.prototype.slice,'length',{writable:false,enumerable:false,configurable:true,});"# = some true := by kernel_rfl
theorem asserted_match : checked r#"assert(String.prototype.match.hasOwnProperty('length'));assert.sameValue(String.prototype.match.length,1);verifyProperty(String.prototype.match,'length',{writable:false,enumerable:false,configurable:true,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringMethodProbe.Ordinary.guarded_slice
#print axioms JsProof.Test262.StringMethodProbe.Ordinary.asserted_match

end JsProof.Test262.StringMethodProbe.Ordinary
