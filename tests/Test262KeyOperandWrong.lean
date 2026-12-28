import Test262KeyOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeyOperand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := KeyOperand.lexAll s | none
  let c ← KeyOperand.parse ts
  return KeyOperand.check c

theorem late_override : checked r#"var host={}; var used=false; var early=false; var base={}; base.toString=function(){early=true;return "fromParent";}; var Link=function(){}; Link.prototype=base; var point=new Link(); point.valueOf=function(){used=true;return "direct";}; Object.defineProperty(host,point,{});assert(host.hasOwnProperty("direct"));"# = some false := by kernel_rfl
theorem marker_missing : checked r#"var out={}; var first=false; var later=false; var k={toString:function(){first=true;return [2];},valueOf:function(){later=true;return {};}};assert.throws(TypeError,function(){Object.defineProperty(out,k,{});});assert.sameValue(later,false);"# = some false := by kernel_rfl
theorem round_to_next : checked r#"var db={"1e+22":"key"};var d=Object.getOwnPropertyDescriptor(db,10000000000000000000000.972);assert.sameValue(d.value,"rounded");"# = some false := by kernel_rfl
theorem unexpected_call : checked r#"var rec={"[object Object]":"ordinary","late":"ignored"}; var seen=false; var key={valueOf:function(){seen=true;return "late";}}; var d=Object.getOwnPropertyDescriptor(rec,key);assert(seen);"# = some false := by kernel_rfl
theorem borrowed_value : checked r#"var rec={"item":"ready"}; var mark=false; var alias={toString:function(){return {};},valueOf:function(){mark=true;return "item";}};var saved=Object.getOwnPropertyDescriptor(rec,alias);assert.sameValue(saved.value,"item");"# = some false := by kernel_rfl
theorem decimal_point : checked r#"var tab={};Object.defineProperty(tab,999999999999999999999.7,{});assert(tab.hasOwnProperty("1000000000000000000000"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.KeyOperand.Wrong.late_override
#print axioms JsProof.Test262.KeyOperand.Wrong.marker_missing
#print axioms JsProof.Test262.KeyOperand.Wrong.round_to_next
#print axioms JsProof.Test262.KeyOperand.Wrong.unexpected_call
#print axioms JsProof.Test262.KeyOperand.Wrong.borrowed_value
#print axioms JsProof.Test262.KeyOperand.Wrong.decimal_point

end JsProof.Test262.KeyOperand.Wrong
