import Test262HTMLDDADelegate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDADelegate.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDADelegate.lexAll s | return false
  return (HTMLDDADelegate.parse ts).isSome

theorem excluded_next_arg : admitted r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return this;},next(){return {};},return:exotic};var machine=(function*(){yield* src;})();machine.next(val);assert.throws(TypeError,function(){var val="";machine.return(val);},"late failure");"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return this;},next(){return {};},return:exotic};var machine=(function*(){yield* src;})();machine.next();assert.throws(TypeError,function(){var val="";machine.return();},"late failure");"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var exotic=$262.IsHTMLDDA;var hits=0;var src={[Symbol.iterator](){return this;},next(){return {done:false};},throw:exotic,return(){count+=1;return {done:true};},};var machine=(function*(){yield* src;})();machine.next();assert.throws(TypeError,function(){var val="";machine.throw(val);},"late failure");assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return this;},next(){return {};},return:exotic};var machine=(function*(){yield* src;})();machine.next();assert.throws(TypeError,function(){var machine="";machine.return(machine);},"late failure");"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return this;},next(){return {};},return:exotic};var machine=(function*(){yield
* src;})();machine.next();assert.throws(TypeError,function(){var val="";machine.return(val);},"late failure");"# = false := by kernel_rfl
theorem excluded_double : admitted r#"function* pass(x){yield* x;}var changed=false;var r=pass({[Symbol.iterator](){return this;},next(){return {done:false};},throw:$262.IsHTMLDDA,return(){changed=true;return {done:false};},});r.next();assert.throws(TypeError,()
=>r.throw(""));assert.sameValue(changed,false);"# = false := by kernel_rfl
theorem excluded_break_loop : admitted r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return this;},next(){return {};},return:exotic};assert.throws(TypeError,function(){for(var element of src)continue;});"# = false := by kernel_rfl
theorem excluded_truth : admitted r#"function* pass(x){yield* x;}var changed=false;var r=pass({[Symbol.iterator](){return this;},next(){return {done:true};},throw:$262.IsHTMLDDA,return(){changed=true;return {done:false};},});r.next();assert.throws(TypeError,()=>r.throw(""));assert.sameValue(changed,false);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var exotic=$262.IsHTMLDDA;var src={[Symbol.iterator](){return src;},next(){return {};},return:exotic};var machine=(function*(){yield* src;})();machine.next();assert.throws(TypeError,function(){var val="";machine.return(val);},"late failure");"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"var exotic=$262.IsHTMLDDA;var hits=0;var src={[Symbol.iterator](){return this;},next(){return {done:false};},throw:exotic,return(){hits+=1;return {done:true};},};var machine=(function*(){yield* src;})();machine.next();assert.throws(TypeError,function(){var val="";machine.return(val);},"late failure");assert.sameValue(hits,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_next_arg
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_missing
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_alias
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_line
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_double
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_break_loop
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_truth
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_receiver
#print axioms JsProof.Test262.HTMLDDADelegate.Boundary.excluded_wrong_method

end JsProof.Test262.HTMLDDADelegate.Boundary
