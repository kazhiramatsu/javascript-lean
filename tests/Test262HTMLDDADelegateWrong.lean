import Test262HTMLDDADelegate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDADelegate.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDADelegate.lexAll s | none
  let c ← HTMLDDADelegate.parse ts
  return HTMLDDADelegate.check c

theorem wrong_count : checked r#"var exotic=$262.IsHTMLDDA;var hits=0;var src={[Symbol.iterator](){return this;},next(){return {done:false};},throw:exotic,return(){hits+=1;return {done:true};},};var machine=(function*(){yield* src;})();machine.next();assert.throws(TypeError,function(){var val="";machine.throw(val);},"late failure");assert.sameValue(hits,1);"# = some false := by kernel_rfl
theorem wrong_flag : checked r#"function* pass(x){yield* x;}var changed=false;var r=pass({[Symbol.iterator](){return this;},next(){return {done:false};},throw:$262.IsHTMLDDA,return(){changed=true;return {done:false};},});r.next();assert.throws(TypeError,()=>r.throw(""));assert.sameValue(changed,true);"# = some false := by kernel_rfl
theorem wrong_kind : checked r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return this;},next(){return {};},return:exotic};assert.throws(RangeError,function(){for(var element of src)break;});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDADelegate.Wrong.wrong_count
#print axioms JsProof.Test262.HTMLDDADelegate.Wrong.wrong_flag
#print axioms JsProof.Test262.HTMLDDADelegate.Wrong.wrong_kind

end JsProof.Test262.HTMLDDADelegate.Wrong
