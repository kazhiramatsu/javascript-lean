import Test262RegExpGroupOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupOrder.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGroupOrder.lexAll s | none
  let c ← RegExpGroupOrder.parse ts
  return RegExpGroupOrder.check c

theorem literal : checked r#"assert.compareArray(["p","q"],Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/u.exec("q").groups));let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/.exec("p");let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem kept : checked r#"let keys=Object.getOwnPropertyNames(/(?<p>p)|(?<q>q)/du.exec("q").indices.groups);assert.compareArray(keys,["p","q"]);let hits=0;Object.defineProperty(Object.prototype,"x",{set(){hits++;}});let output=/(?<x>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"x",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem alternatives : checked r#"assert.compareArray(["q","p"],Object.getOwnPropertyNames(/(?<q>p)(?<p>q)|(?<p>q)(?<q>p)/du.exec("qp").indices.groups));let hits=0;Object.defineProperty(Object.prototype,"lead",{set(){hits++;}});let output=/(?<lead>p)/d.exec("p").indices;let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"lead",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem nested : checked r#"let keys=Object.getOwnPropertyNames(/(?<full>.(?<part>.))/u.exec("xy").groups);assert.compareArray(keys,["full","part"]);let hits=0;Object.defineProperty(Object.prototype,"trail",{set(){hits++;}});let output=/(?<trail>p)/.exec("p");let view=output.groups;assert.sameValue(hits,0);verifyProperty(view,"trail",{writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpGroupOrder.Ordinary.literal
#print axioms JsProof.Test262.RegExpGroupOrder.Ordinary.kept
#print axioms JsProof.Test262.RegExpGroupOrder.Ordinary.alternatives
#print axioms JsProof.Test262.RegExpGroupOrder.Ordinary.nested

end JsProof.Test262.RegExpGroupOrder.Ordinary
