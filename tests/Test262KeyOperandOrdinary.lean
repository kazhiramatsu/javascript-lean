import Test262KeyOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeyOperand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := KeyOperand.lexAll s | none
  let c ← KeyOperand.parse ts
  return KeyOperand.check c

theorem borrowed_hint : checked r#"var host={}; var used=false; var early=false; var base={}; base.toString=function(){early=true;return "fromParent";}; var Link=function(){}; Link.prototype=base; var point=new Link(); point.valueOf=function(){used=true;return "direct";}; Object.defineProperty(host,point,{});assert(host.hasOwnProperty("fromParent"));assert(early);assert.sameValue(used,false);"# = some true := by kernel_rfl
theorem shared_rounding : checked r#"var db={"1e+22":"key"};var d=Object.getOwnPropertyDescriptor(db,10000000000000000000000.972);assert(typeof d !== "undefined");assert.sameValue(d.value,"key");"# = some true := by kernel_rfl
theorem missing_hint : checked r#"var rec={"[object Object]":"ordinary","late":"ignored"}; var seen=false; var key={valueOf:function(){seen=true;return "late";}}; var d=Object.getOwnPropertyDescriptor(rec,key);assert.sameValue(d.value,"ordinary");assert.sameValue(seen,false);"# = some true := by kernel_rfl
theorem no_primitive : checked r#"var out={}; var first=false; var later=false; var k={toString:function(){first=true;return [2];},valueOf:function(){later=true;return {};}};assert.throws(TypeError,function(){Object.defineProperty(out,k,{});});assert(first);assert(later);"# = some true := by kernel_rfl
theorem fallback_read : checked r#"var rec={"item":"ready"}; var mark=false; var alias={toString:function(){return {};},valueOf:function(){mark=true;return "item";}};var saved=Object.getOwnPropertyDescriptor(rec,alias);assert(mark);assert.sameValue(saved.value,"ready");"# = some true := by kernel_rfl
theorem direct_units : checked r#"var data={};Object.defineProperty(data,"α🚀",{});assert(data.hasOwnProperty("α🚀"));"# = some true := by kernel_rfl
theorem signed_zero : checked r#"var item={"0":12};var result=Object.getOwnPropertyDescriptor(item,-0.0);assert.sameValue(result.value,12);"# = some true := by kernel_rfl
theorem callable_second : checked r#"var x={};var y={toString:undefined,valueOf:function(){return true;}};Object.defineProperty(x,y,{});assert(x.hasOwnProperty("true"));"# = some true := by kernel_rfl
theorem lookup_failure : checked r#"var obj={};var y={toString:function(){return {};}};assert.throws(TypeError,function(){Object.getOwnPropertyDescriptor(obj,y);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.KeyOperand.Ordinary.borrowed_hint
#print axioms JsProof.Test262.KeyOperand.Ordinary.shared_rounding
#print axioms JsProof.Test262.KeyOperand.Ordinary.missing_hint
#print axioms JsProof.Test262.KeyOperand.Ordinary.no_primitive
#print axioms JsProof.Test262.KeyOperand.Ordinary.fallback_read
#print axioms JsProof.Test262.KeyOperand.Ordinary.direct_units
#print axioms JsProof.Test262.KeyOperand.Ordinary.signed_zero
#print axioms JsProof.Test262.KeyOperand.Ordinary.callable_second
#print axioms JsProof.Test262.KeyOperand.Ordinary.lookup_failure

end JsProof.Test262.KeyOperand.Ordinary
