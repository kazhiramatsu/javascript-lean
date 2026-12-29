import Test262GlobalBagFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.GlobalBagFailure.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := GlobalBagFailure.lexAll s | return false
  return (GlobalBagFailure.parse ts).isSome

theorem excluded_catch_shadow : admitted r#"var global=this; var output={}; var visited=false; try { Object.defineProperty(this,"extraInfo",{get:function(){visited=(this===global); return {};}, enumerable:true, configurable:true}); Object.defineProperties(output,this); } catch(visited){ if (!(visited instanceof TypeError)) { throw new Test262Error("unexpected failure "+visited); } visited=true; } finally { delete this.extraInfo; } assert(visited,"wrong state");"# = false := by kernel_rfl
theorem excluded_descriptor_field : admitted r#"var global=this; var output={}; var visited=false; try { Object.defineProperty(this,"writable",{get:function(){visited=(this===global); return {};}, enumerable:true, configurable:true}); Object.defineProperties(output,this); } catch(problem){ if (!(problem instanceof TypeError)) { throw new Test262Error("unexpected failure "+problem); } visited=true; } finally { delete this.writable; } assert(visited,"wrong state");"# = false := by kernel_rfl
theorem excluded_different_receiver : admitted r#"var global=this; var output={}; var visited=false; try { Object.defineProperty(this,"extraInfo",{get:function(){visited=(this===global); return {};}, enumerable:true, configurable:true}); Object.defineProperties(output,output); } catch(problem){ if (!(problem instanceof TypeError)) { throw new Test262Error("unexpected failure "+problem); } visited=true; } finally { delete this.extraInfo; } assert(visited,"wrong state");"# = false := by kernel_rfl
theorem excluded_wrong_error : admitted r#"var global=this; var output={}; var visited=false; try { Object.defineProperty(this,"extraInfo",{get:function(){visited=(this===global); return {};}, enumerable:true, configurable:true}); Object.defineProperties(output,this); } catch(problem){ if (!(problem instanceof ReferenceError)) { throw new Test262Error("unexpected failure "+problem); } visited=true; } finally { delete this.extraInfo; } assert(visited,"wrong state");"# = false := by kernel_rfl

#print axioms JsProof.Test262.GlobalBagFailure.Boundary.excluded_catch_shadow
#print axioms JsProof.Test262.GlobalBagFailure.Boundary.excluded_descriptor_field
#print axioms JsProof.Test262.GlobalBagFailure.Boundary.excluded_different_receiver
#print axioms JsProof.Test262.GlobalBagFailure.Boundary.excluded_wrong_error

end JsProof.Test262.GlobalBagFailure.Boundary
