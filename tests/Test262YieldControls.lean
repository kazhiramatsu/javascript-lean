import Test262Reflexivity
import Test262YieldCorrect
import Test262LoopExit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
namespace JsProof.Test262.Destructuring.YieldControls

private def checked (body : String) : Option Bool := do
  let .ok ts := Write.lexAll body | none
  let some p := Yielding.parse ts | none
  return p.all

theorem nextValue : checked r#"var box={}, x, iter, observed; iter = (function*(){ var value; var list=[]; value=[x=yield]=list; assert.sameValue(value,list); })(); observed=iter.next(); assert.sameValue(observed.done,false); assert.sameValue(x,undefined); observed=iter.next(5); assert.sameValue(observed.done,true); assert.sameValue(x,5);"# = some true := by kernel_rfl

theorem nextValueWrong : checked r#"var box={}, x, iter, observed; iter = (function*(){ var value; var list=[]; value=[x=yield]=list; assert.sameValue(value,list); })(); observed=iter.next(); assert.sameValue(observed.done,false); assert.sameValue(x,undefined); observed=iter.next(5); assert.sameValue(observed.done,true); assert.sameValue(x,9);"# = some false := by kernel_rfl

theorem key : checked r#"var box={}, x, iter, observed; iter = (function*(){ var value; var list=[7]; value=[box[yield]]=list; assert.sameValue(value,list); })(); observed=iter.next(); assert.sameValue(observed.done,false); assert.sameValue(box.k,undefined); observed=iter.next('k'); assert.sameValue(observed.done,true); assert.sameValue(box.k,7);"# = some true := by kernel_rfl

theorem keyWrong : checked r#"var box={}, x, iter, observed; iter = (function*(){ var value; var list=[7]; value=[box[yield]]=list; assert.sameValue(value,list); })(); observed=iter.next(); assert.sameValue(observed.done,false); assert.sameValue(box.k,7); observed=iter.next('k'); assert.sameValue(observed.done,true); assert.sameValue(box.k,7);"# = some false := by kernel_rfl

theorem nested : checked r#"var box={}, x, iter, observed; iter = (function*(){ var value; var list=[{}]; value=[{x=yield}]=list; assert.sameValue(value,list); })(); observed=iter.next(); assert.sameValue(observed.done,false);  observed=iter.next(8); assert.sameValue(observed.done,true); assert.sameValue(x,8);"# = some true := by kernel_rfl

theorem nestedWrong : checked r#"var box={}, x, iter, observed; iter = (function*(){ var value; var list=[{}]; value=[{x=yield}]=list; assert.sameValue(value,list); })(); observed=iter.next(); assert.sameValue(observed.done,false);  observed=iter.next(8); assert.sameValue(observed.done,true); assert.sameValue(x,undefined);"# = some false := by kernel_rfl

theorem restBefore : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;throw new Test262Error();},return(){ends+=1;return {};}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[...{}[yield]]=source;assert.sameValue(out,source);} var it=gen();it.next();var v=it.return(99);assert.sameValue(v.value,99);assert.sameValue(steps,0);assert.sameValue(ends,1);"# = some true := by kernel_rfl

theorem restBeforeWrong : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;throw new Test262Error();},return(){ends+=1;return {};}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[...{}[yield]]=source;assert.sameValue(out,source);} var it=gen();it.next();var v=it.return(99);assert.sameValue(v.value,99);assert.sameValue(steps,1);assert.sameValue(ends,1);"# = some false := by kernel_rfl

theorem defaultAfter : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:false,value:undefined};},return(){ends+=1;return {};}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[{}=yield]=source;assert.sameValue(out,source);} var it=gen();it.next();var v=it.return(7);assert(v.done);assert.sameValue(v.value,7);assert.sameValue(steps,1);assert.sameValue(ends,1);"# = some true := by kernel_rfl

theorem defaultAfterWrong : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:false,value:undefined};},return(){ends+=1;return {};}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[{}=yield]=source;assert.sameValue(out,source);} var it=gen();it.next();var v=it.return(7);assert(v.done);assert.sameValue(v.value,7);assert.sameValue(steps,0);assert.sameValue(ends,1);"# = some false := by kernel_rfl

theorem failClose : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:false,value:undefined};},return(){ends+=1;throw new Test262Error();}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[{}[yield]]=source;assert.sameValue(out,source);} var it=gen();it.next();assert.throws(Test262Error,function(){it.return();});assert.sameValue(steps,0);assert.sameValue(ends,1);"# = some true := by kernel_rfl

theorem failCloseWrong : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:false,value:undefined};},return(){ends+=1;throw new Test262Error();}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[{}[yield]]=source;assert.sameValue(out,source);} var it=gen();it.next();assert.throws(TypeError,function(){it.return();});assert.sameValue(steps,0);assert.sameValue(ends,1);"# = some false := by kernel_rfl

theorem badReturn : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:false,value:undefined};},return(){ends+=1;return null;}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[...{}[yield]]=source;assert.sameValue(out,source);} var it=gen();it.next();assert.throws(TypeError,function(){it.return();});"# = some true := by kernel_rfl

theorem badReturnWrong : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:false,value:undefined};},return(){ends+=1;return null;}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[...{}[yield]]=source;assert.sameValue(out,source);} var it=gen();it.next();assert.throws(ReferenceError,function(){it.return();});"# = some false := by kernel_rfl

theorem exhausted : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:true};},return(){ends+=1;throw new Test262Error();}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[{}=yield]=source;assert.sameValue(out,source);} var it=gen();it.next();var v=it.return(11);assert.sameValue(v.value,11);assert.sameValue(ends,0);"# = some true := by kernel_rfl

theorem exhaustedWrong : checked r#"var steps=0,ends=0; var input={}; var obj={next(){steps+=1;return {done:true};},return(){ends+=1;throw new Test262Error();}}; input[Symbol.iterator]=function(){return obj;}; function* gen(){var out;var source=input;out=[{}=yield]=source;assert.sameValue(out,source);} var it=gen();it.next();var v=it.return(11);assert.sameValue(v.value,11);assert.sameValue(ends,1);"# = some false := by kernel_rfl

private def probe (body : String) : Option Bool := do
  let .ok ts := Destructuring.lexAll body | none
  let some p := LoopExit.parse ts | none
  return p.check

theorem outerReturn : probe r#"const input=(function*(){yield;yield;})();function run(){for (const [,] of [input]){return;}}run();assert.sameValue(input.next().done,true);"# = some true := by kernel_rfl

theorem outerReturnWrong : probe r#"const input=(function*(){yield;yield;})();function run(){for (const [,] of [input]){return;}}run();assert.sameValue(input.next().done,false);"# = some false := by kernel_rfl

theorem ordinaryReturn : probe r#"const input=(function*(){yield;yield;})();function run(){for (var [,]=input;;){return;}}run();assert.sameValue(input.next().done,true);"# = some true := by kernel_rfl

theorem ordinaryReturnWrong : probe r#"const input=(function*(){yield;yield;})();function run(){for (var [,]=input;;){return;}}run();assert.sameValue(input.next().done,false);"# = some false := by kernel_rfl

theorem restDrain : probe r#"const input=(function*(){yield;yield;})();function run(){for (let [...x] of [input]){return;}}run();assert.sameValue(input.next().done,true);"# = some true := by kernel_rfl

theorem restDrainWrong : probe r#"const input=(function*(){yield;yield;})();function run(){for (let [...x] of [input]){return;}}run();assert.sameValue(input.next().done,false);"# = some false := by kernel_rfl

theorem emptyClose : probe r#"const input=(function*(){yield;yield;})();function run(){for (let []=input;;){return;}}run();assert.sameValue(input.next().done,true);"# = some true := by kernel_rfl

theorem emptyCloseWrong : probe r#"const input=(function*(){yield;yield;})();function run(){for (let []=input;;){return;}}run();assert.sameValue(input.next().done,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.Destructuring.YieldControls.nextValue
#print axioms JsProof.Test262.Destructuring.YieldControls.nextValueWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.key
#print axioms JsProof.Test262.Destructuring.YieldControls.keyWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.nested
#print axioms JsProof.Test262.Destructuring.YieldControls.nestedWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.restBefore
#print axioms JsProof.Test262.Destructuring.YieldControls.restBeforeWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.defaultAfter
#print axioms JsProof.Test262.Destructuring.YieldControls.defaultAfterWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.failClose
#print axioms JsProof.Test262.Destructuring.YieldControls.failCloseWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.badReturn
#print axioms JsProof.Test262.Destructuring.YieldControls.badReturnWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.exhausted
#print axioms JsProof.Test262.Destructuring.YieldControls.exhaustedWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.outerReturn
#print axioms JsProof.Test262.Destructuring.YieldControls.outerReturnWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.ordinaryReturn
#print axioms JsProof.Test262.Destructuring.YieldControls.ordinaryReturnWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.restDrain
#print axioms JsProof.Test262.Destructuring.YieldControls.restDrainWrong
#print axioms JsProof.Test262.Destructuring.YieldControls.emptyClose
#print axioms JsProof.Test262.Destructuring.YieldControls.emptyCloseWrong

end JsProof.Test262.Destructuring.YieldControls
