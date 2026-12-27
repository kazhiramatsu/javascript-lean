import Test262StringExotic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace JsProof.Test262.StringExotic.Helper

private def checked (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  return check true (← parse ts)

theorem visible : checked r#"var sample=new String('ab');verifyProperty(sample,'1',{configurable:false,enumerable:true,writable:false,});assert.sameValue(sample[1],'b');"# = some true := by kernel_rfl

theorem writable : checked r#"var sample=new String('ab');verifyProperty(sample,'1',{writable:true,enumerable:true,configurable:false});"# = some false := by kernel_rfl

theorem hidden : checked r#"var cell=new String('yz');verifyProperty(cell,'0',{enumerable:false,writable:false,configurable:false});"# = some false := by kernel_rfl

theorem removable : checked r#"var cell=new String('xy');verifyProperty(cell,'0',{writable:false,enumerable:true,configurable:true});"# = some false := by kernel_rfl

end JsProof.Test262.StringExotic.Helper

#print axioms JsProof.Test262.StringExotic.Helper.visible
#print axioms JsProof.Test262.StringExotic.Helper.writable
#print axioms JsProof.Test262.StringExotic.Helper.hidden
#print axioms JsProof.Test262.StringExotic.Helper.removable
