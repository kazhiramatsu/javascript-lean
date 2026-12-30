import Test262RegExpGroupOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupOrder.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpGroupOrder.lexAll s | return false
  return (RegExpGroupOrder.parse ts).isSome

theorem excluded_shadow : admitted r#"let view=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(view,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_method : admitted r#"let keys=Object.keys(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_ref : admitted r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(unknown,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits
++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_body : admitted r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_tuple : admitted r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["p",other]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});use();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_ref
#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_tuple
#print axioms JsProof.Test262.RegExpGroupOrder.Boundary.excluded_trailing

end JsProof.Test262.RegExpGroupOrder.Boundary
