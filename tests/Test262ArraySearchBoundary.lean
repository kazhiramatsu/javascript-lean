import Test262ArraySearch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SearchScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem badVar : accepted "var Array = []; assert.sameValue([].includes(1),false);" = false := by kernel_rfl

theorem badAssert : accepted "var assert = []; assert.sameValue([].includes(1),false);" = false := by kernel_rfl

theorem badNumber : accepted "var Number = {}; [1].indexOf(1);" = false := by kernel_rfl

theorem shadowMethod : accepted "var a=[];a.includes=1;assert.sameValue(a.includes(1),true);" = false := by kernel_rfl

theorem replaceBuiltin : accepted "Array.prototype.indexOf=1;assert.sameValue([0].indexOf(0),0);" = false := by kernel_rfl

theorem coercion : accepted "var obj={length:{valueOf:function(){return 1;}}};" = false := by kernel_rfl

theorem protoMagic : accepted "var a = {__proto__:1};" = false := by kernel_rfl

theorem computed : accepted "var a = {[0]:2,length:1};" = false := by kernel_rfl

theorem setter : accepted "var obj = {set length(x) {}};" = false := by kernel_rfl

theorem assignAfter : accepted "assert.sameValue([].includes(1),false); garbage;" = false := by kernel_rfl

theorem swallow : accepted "assert.sameValue([].includes(1),false); /*" = false := by kernel_rfl

theorem extraBlock : accepted "assert.throws(TypeError,function(){[].indexOf.call(null);return;});" = false := by kernel_rfl

theorem nonMethod : accepted "assert.sameValue([].find(1),0);" = false := by kernel_rfl

theorem methodSplice : accepted "assert.sameValue([].index/**/Of(1),0);" = false := by kernel_rfl

theorem doubleDecimal : accepted "assert.sameValue([1.2.3].indexOf(1),0);" = false := by kernel_rfl

theorem whitespaceDecimal : accepted "assert.sameValue([1 . 5].indexOf(1),0);" = false := by kernel_rfl

theorem unaryBigIntPlus : accepted "assert.sameValue([+1n].indexOf(1n),0);" = false := by kernel_rfl

theorem leadingZero : accepted "assert.sameValue([08].indexOf(8),0);" = false := by kernel_rfl

end JsProof.Test262.SearchScripts.Boundary

#print axioms JsProof.Test262.SearchScripts.Boundary.badVar
#print axioms JsProof.Test262.SearchScripts.Boundary.badAssert
#print axioms JsProof.Test262.SearchScripts.Boundary.badNumber
#print axioms JsProof.Test262.SearchScripts.Boundary.shadowMethod
#print axioms JsProof.Test262.SearchScripts.Boundary.replaceBuiltin
#print axioms JsProof.Test262.SearchScripts.Boundary.coercion
#print axioms JsProof.Test262.SearchScripts.Boundary.protoMagic
#print axioms JsProof.Test262.SearchScripts.Boundary.computed
#print axioms JsProof.Test262.SearchScripts.Boundary.setter
#print axioms JsProof.Test262.SearchScripts.Boundary.assignAfter
#print axioms JsProof.Test262.SearchScripts.Boundary.swallow
#print axioms JsProof.Test262.SearchScripts.Boundary.extraBlock
#print axioms JsProof.Test262.SearchScripts.Boundary.nonMethod
#print axioms JsProof.Test262.SearchScripts.Boundary.methodSplice
#print axioms JsProof.Test262.SearchScripts.Boundary.doubleDecimal
#print axioms JsProof.Test262.SearchScripts.Boundary.whitespaceDecimal
#print axioms JsProof.Test262.SearchScripts.Boundary.unaryBigIntPlus
#print axioms JsProof.Test262.SearchScripts.Boundary.leadingZero
