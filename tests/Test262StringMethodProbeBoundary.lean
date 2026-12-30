import Test262StringMethodProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodProbe.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringMethodProbe.lexAll s | return false
  return (StringMethodProbe.parse ts).isSome

theorem excluded_divergent : admitted r#"assert(String.prototype.slice.hasOwnProperty('length'));assert.sameValue(String.prototype.match.length,1);verifyProperty(String.prototype.match,'length',{writable:false,enumerable:false,configurable:true,});"# = false := by kernel_rfl
theorem excluded_different : admitted r#"assert(String.prototype.match.hasOwnProperty('name'));assert.sameValue(String.prototype.match.length,1);verifyProperty(String.prototype.match,'length',{writable:false,enumerable:false,configurable:true,});"# = false := by kernel_rfl
theorem excluded_nonliteral : admitted r#"if(!(String.prototype.slice.hasOwnProperty('length'))){throw new Test262Error('missing'+String.prototype.slice.hasOwnProperty('length'));}if(String.prototype.slice.length!==2){throw new Test262Error('count'+String.prototype.slice.length);}verifyProperty(String.prototype.slice,'length',{writable:tag,enumerable:false,configurable:true,});"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"assert(String.prototype.match.hasOwnProperty('length'));assert.sameValue(String.prototype.match.length,1);verifyProperty(String.prototype.match,'length',{writable:false,writable:false,enumerable:false,configurable:true,});"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"if(!(String.prototype.slice.hasOwnProperty('length'))){throw
new Test262Error('missing'+String.prototype.slice.hasOwnProperty('length'));}if(String.prototype.slice.length!==2){throw new Test262Error('count'+String.prototype.slice.length);}verifyProperty(String.prototype.slice,'length',{writable:false,enumerable:false,configurable:true,});"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"if(!(String.prototype.slice.hasOwnProperty('length'))){throw new Test262Error('missing'+String.prototype.slice.hasOwnProperty('length'));}if(String.prototype.slice.length!==2){throw new Test262Error('count'+String.prototype.slice.length);}verifyProperty(String.prototype.slice,'length',{writable:false,enumerable:false,configurable:true,});void 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringMethodProbe.Boundary.excluded_divergent
#print axioms JsProof.Test262.StringMethodProbe.Boundary.excluded_different
#print axioms JsProof.Test262.StringMethodProbe.Boundary.excluded_nonliteral
#print axioms JsProof.Test262.StringMethodProbe.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringMethodProbe.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringMethodProbe.Boundary.excluded_tail

end JsProof.Test262.StringMethodProbe.Boundary
