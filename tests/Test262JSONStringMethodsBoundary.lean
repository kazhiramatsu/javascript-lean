import Test262JSONStringMethods
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringMethods.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONStringMethods.lexAll s | return false
  return (JSONStringMethods.parse ts).isSome

theorem excluded_captured : admitted r#"var a=1;assert.sameValue(JSON.stringify({toJSON:function(){return a;}}),'1');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var JSON=3;assert.sameValue(JSON.stringify(2),'2');"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"assert.sameValue(JSON.stringify({get x(){return 2;}}),'{}');"# = false := by kernel_rfl
theorem excluded_factory : admitted r#"var convert=function(j,x){if(x==='s'){var box=new String('r');box.toString=function(){return 'ok';};box.valueOf=function(){throw new Test262Error('fallback');};return x;}return x;};assert.sameValue(JSON.stringify(['s'],convert),'["ok"]');"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var convert=function(j,x){if(x==='s'){var box=new String('r');box.toString=function(){return 'ok';};this.valueOf=function(){throw new Test262Error('fallback');};return box;}return x;};assert.sameValue(JSON.stringify(['s'],convert),'["ok"]');"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"var convert=function(j,x){if(x==='s'){var box=new String('r');box.toString=function(){return eval('0');};box.valueOf=function(){throw new Test262Error('fallback');};return box;}return x;};assert.sameValue(JSON.stringify(['s'],convert),'["ok"]');"# = false := by kernel_rfl
theorem excluded_spread : admitted r#"var n=new Number(6);n.toString=function(){return 'p';};n.valueOf=function(){return 2;};assert.sameValue(JSON.stringify({p:5},[...n]),'{"p":5}');assert.sameValue(JSON.stringify([1],null,n),JSON.stringify([1],null,2));"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_captured
#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_accessor
#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_factory
#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_receiver
#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_unsafe
#print axioms JsProof.Test262.JSONStringMethods.Boundary.excluded_spread

end JsProof.Test262.JSONStringMethods.Boundary
