import Test262StringCallbackLog
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCallbackLog.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem dots : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(. . .items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem dots_comment : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,./**/..items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem named : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...ledger){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem shadow : accepted "var ref=(function(){return this;})();var assert=[];var action=function(...items){assert.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(assert.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(assert[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem wrong_source : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=needle.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem other_array : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){items.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem arrow : accepted "var ref=(function(){return this;})();var ledger=[];var action=(...items)=>{ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem extra : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);ledger.push([]);" = false := by kernel_rfl

theorem mixed : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[undefined,'q',1,input]);" = false := by kernel_rfl

theorem returned : accepted "var ref=(function(){return\nthis;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem unknown : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,missing);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem rest : accepted "var ref=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[ref,'q',1,input]);" = false := by kernel_rfl

theorem global : accepted "var globalThis=(function(){return this;})();var ledger=[];var action=function(...items){ledger.push([this,...items]);return '!';};var needle=new String('q');var whole=new String('kq');var out=whole.replaceAll(needle,action);assert.sameValue(ledger.length,1);assert.sameValue(out,'k!');var input=whole.toString();assert.compareArray(ledger[0],[globalThis,'q',1,input]);" = false := by kernel_rfl

end JsProof.Test262.StringCallbackLog.Boundary

#print axioms JsProof.Test262.StringCallbackLog.Boundary.dots
#print axioms JsProof.Test262.StringCallbackLog.Boundary.dots_comment
#print axioms JsProof.Test262.StringCallbackLog.Boundary.named
#print axioms JsProof.Test262.StringCallbackLog.Boundary.shadow
#print axioms JsProof.Test262.StringCallbackLog.Boundary.wrong_source
#print axioms JsProof.Test262.StringCallbackLog.Boundary.other_array
#print axioms JsProof.Test262.StringCallbackLog.Boundary.arrow
#print axioms JsProof.Test262.StringCallbackLog.Boundary.extra
#print axioms JsProof.Test262.StringCallbackLog.Boundary.mixed
#print axioms JsProof.Test262.StringCallbackLog.Boundary.returned
#print axioms JsProof.Test262.StringCallbackLog.Boundary.unknown
#print axioms JsProof.Test262.StringCallbackLog.Boundary.rest
#print axioms JsProof.Test262.StringCallbackLog.Boundary.global
