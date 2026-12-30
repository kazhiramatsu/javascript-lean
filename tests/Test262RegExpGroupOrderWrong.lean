import Test262RegExpGroupOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupOrder.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGroupOrder.lexAll s | none
  let c ← RegExpGroupOrder.parse ts
  return RegExpGroupOrder.check c

theorem reversed : checked r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["q","p"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl
theorem omitted : checked r#"assert.compareArray(["q"],Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/u.exec("q").groups));let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/.exec("p");let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl
theorem effect : checked r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/u.exec("q").groups);assert.compareArray(keys,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/.exec("p");let view=output.groups;assert.sameValue(hits,2);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl
theorem descriptor : checked r#"assert.compareArray(["p","q"],Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups));let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:false});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGroupOrder.Wrong.reversed
#print axioms JsProof.Test262.RegExpGroupOrder.Wrong.omitted
#print axioms JsProof.Test262.RegExpGroupOrder.Wrong.effect
#print axioms JsProof.Test262.RegExpGroupOrder.Wrong.descriptor

end JsProof.Test262.RegExpGroupOrder.Wrong
