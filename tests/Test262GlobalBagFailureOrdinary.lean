import Test262GlobalBagFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.GlobalBagFailure.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := GlobalBagFailure.lexAll s | none
  let c ← GlobalBagFailure.parse ts
  return GlobalBagFailure.check c

theorem earlier_invalid : checked r#"var global=this; var output={}; var visited=false; try { Object.defineProperty(this,"extraInfo",{get:function(){visited=(this===global); return {};}, enumerable:true, configurable:true}); Object.defineProperties(output,this); } catch(problem){ if (!(problem instanceof TypeError)) { throw new Test262Error("unexpected failure "+problem); } visited=true; } finally { delete this.extraInfo; } assert(visited,"wrong state");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.GlobalBagFailure.Ordinary.earlier_invalid

end JsProof.Test262.GlobalBagFailure.Ordinary
