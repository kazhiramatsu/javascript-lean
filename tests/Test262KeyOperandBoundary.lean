import Test262KeyOperand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeyOperand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := KeyOperand.lexAll s | return false
  return (KeyOperand.parse ts).isSome

theorem excluded_unstable_number : admitted r#"var rec={};Object.defineProperty(rec,9007199254740993.00001,{});assert(rec.hasOwnProperty("9007199254740992"));"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var rec={"[object Object]":"ordinary","late":"ignored"}; var rec=false; var key={valueOf:function(){seen=true;return "late";}}; var d=Object.getOwnPropertyDescriptor(rec,key);assert(seen);"# = false := by kernel_rfl
theorem excluded_inherited_write : admitted r#"var host={}; var used=false; var early=false; var base={}; base.toString=function(){early=true;return "fromParent";}; var Link=function(){}; Link.prototype=base; var point=new Link(); point.__proto__=function(){used=true;return "direct";}; Object.defineProperty(host,point,{});assert(used);"# = false := by kernel_rfl
theorem excluded_return_break : admitted r#"var rec={"item":"ready"}; var mark=false; var alias={toString:function(){return {};},valueOf:function(){mark=true;return /*
*/ "item";}};var saved=Object.getOwnPropertyDescriptor(rec,alias);assert(mark);"# = false := by kernel_rfl
theorem excluded_unknown_marker : admitted r#"var out={}; var first=false; var later=false; var k={toString:function(){missing=true;return [2];},valueOf:function(){later=true;return {};}};assert.throws(TypeError,function(){Object.defineProperty(out,k,{});});"# = false := by kernel_rfl
theorem excluded_split_ne : admitted r#"var db={"1e+22":"key"};var d=Object.getOwnPropertyDescriptor(db,10000000000000000000000.972);assert(typeof d ! == "undefined");"# = false := by kernel_rfl
theorem excluded_proto_literal : admitted r#"var rec={"[object Object]":"ordinary","__proto__":"ignored"}; var seen=false; var key={valueOf:function(){seen=true;return "late";}}; var d=Object.getOwnPropertyDescriptor(rec,key);assert(seen);"# = false := by kernel_rfl
theorem excluded_descriptor_alias : admitted r#"var db={"1e+22":"key"};var d=Object.getOwnPropertyDescriptor(db,10000000000000000000000.972);assert.sameValue(alias.value,"key");"# = false := by kernel_rfl
theorem excluded_wrong_error : admitted r#"var out={}; var first=false; var later=false; var k={toString:function(){first=true;return [2];},valueOf:function(){later=true;return {};}};assert.throws(RangeError,function(){Object.defineProperty(out,k,{});});"# = false := by kernel_rfl
theorem excluded_unbound_constructor : admitted r#"var host={}; var used=false; var early=false; var base={}; base.toString=function(){early=true;return "fromParent";}; var Link=function(){}; Link.prototype=base; var point=new Host(); point.valueOf=function(){used=true;return "direct";}; Object.defineProperty(host,point,{});assert(used);"# = false := by kernel_rfl
theorem excluded_global_shadow : admitted r#"var host={}; var used=false; var early=false; var base={}; base.toString=function(){early=true;return "fromParent";}; var Object=function(){}; Object.prototype=base; var point=new Object(); point.valueOf=function(){used=true;return "direct";}; Object.defineProperty(host,point,{});assert(early);"# = false := by kernel_rfl
theorem excluded_missing_term : admitted r#"var rec={};Object.defineProperty(rec,0.,{});assert(rec.hasOwnProperty("0"));"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var host={}; var used=false; var early=false; var base={}; base.toString=function(){early=true;return "fromParent";}; var Link=function(){}; Link.prototype=base; var point=new Link(); point.valueOf=function(){used=true;return "direct";}; Object.defineProperty(host,point,{});assert(early);throw 1;"# = false := by kernel_rfl

#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_unstable_number
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_duplicate
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_inherited_write
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_return_break
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_unknown_marker
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_split_ne
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_proto_literal
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_descriptor_alias
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_unbound_constructor
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_global_shadow
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_missing_term
#print axioms JsProof.Test262.KeyOperand.Boundary.excluded_trailing

end JsProof.Test262.KeyOperand.Boundary
