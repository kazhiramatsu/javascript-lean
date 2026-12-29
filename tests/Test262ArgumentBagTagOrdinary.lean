import Test262ArgumentBagTag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentBagTag.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentBagTag.lexAll s | none
  let c ← ArgumentBagTag.parse ts
  return ArgumentBagTag.check c

theorem argument_tag : checked r#"var output={}; var observed=false; var Build=function(){return arguments;}; var descriptors=new Build(); Object.defineProperty(descriptors,"datum",{get:function(){ observed=("[object Arguments]"===Object.prototype.toString.call(this)); return {}; }, enumerable:true}); Object.defineProperties(output,descriptors); assert(observed,"unexpected getter receiver");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentBagTag.Ordinary.argument_tag

end JsProof.Test262.ArgumentBagTag.Ordinary
