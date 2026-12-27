import Test262Reflexivity
import Test262WriteCorrect

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write.IteratorControls

-- A false result here requires successful lexing and parsing. Node
-- also runs the same sources with the corresponding Script modes.
def checked (modes : Modes) (helpers : Bool) (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse ts
  return p.all modes helpers

theorem first : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [x]=i; assert.sameValue(n,1); assert.sameValue(m,1);"# = some true := by kernel_rfl

theorem first_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [x]=i; assert.sameValue(n,1); assert.sameValue(m,0);"# = some false := by kernel_rfl

theorem empty : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; []=i; assert.sameValue(m,1); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem empty_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; []=i; assert.sameValue(m,1); assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem drain : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [...x]=i; assert.sameValue(x.length,4); assert.sameValue(n,5); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem drain_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [...x]=i; assert.sameValue(x.length,4); assert.sameValue(n,4); assert.sameValue(m,0);"# = some false := by kernel_rfl

theorem drain_count : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {value:n,done:n>2};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [...x]=i; assert.compareArray(x,[1,2]); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem drain_count_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {value:n,done:n>2};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [...x]=i; assert.compareArray(x,[2,1]); assert.sameValue(m,0);"# = some false := by kernel_rfl

theorem getter_abrupt : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;throw new Test262Error();},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; assert.throws(Test262Error,function(){ [x]=i; }); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem getter_abrupt_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;throw new Test262Error();},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; assert.throws(Test262Error,function(){ [x]=i; }); assert.sameValue(m,1);"# = some false := by kernel_rfl

theorem skip_done : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:true};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [x]=i; assert.sameValue(n,1); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem skip_done_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:true};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; [x]=i; assert.sameValue(n,1); assert.sameValue(m,1);"# = some false := by kernel_rfl

theorem throw_close : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;throw new Test262Error();},}; i[Symbol.iterator]=function(){return o;}; assert.throws(Test262Error,function(){ []=i; }); assert.sameValue(m,1);"# = some true := by kernel_rfl

theorem throw_close_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;throw new Test262Error();},}; i[Symbol.iterator]=function(){return o;}; assert.throws(Test262Error,function(){ []=i; }); assert.sameValue(m,0);"# = some false := by kernel_rfl

theorem no_method : checked .both false r#"var n=0,m=0,x; var i={}; var o={return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; assert.throws(TypeError,function(){[x]=i;}); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem no_method_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; assert.throws(TypeError,function(){[x]=i;}); assert.sameValue(m,1);"# = some false := by kernel_rfl

theorem no_step : checked .both false r#"var n=0,m=0,x; var i={}; var o={return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; []=i; assert.sameValue(m,1);"# = some true := by kernel_rfl

theorem no_step_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; []=i; assert.sameValue(m,0);"# = some false := by kernel_rfl

theorem bad_result : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return null;},}; i[Symbol.iterator]=function(){return o;}; assert.throws(TypeError,function(){[,]=i;}); assert.sameValue(m,1);"# = some true := by kernel_rfl

theorem bad_result_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return null;},}; i[Symbol.iterator]=function(){return o;}; assert.throws(TypeError,function(){[,]=i;}); assert.sameValue(m,0);"# = some false := by kernel_rfl

theorem preserve_error : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;throw new OtherError();},}; i[Symbol.iterator]=function(){return o;}; function OtherError(){} var f=function(){throw new Test262Error();}; assert.throws(Test262Error,function(){[{}[f()]]=i;}); assert.sameValue(n,0); assert.sameValue(m,1);"# = some true := by kernel_rfl

theorem preserve_error_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;throw new OtherError();},}; i[Symbol.iterator]=function(){return o;}; function OtherError(){} var f=function(){throw new Test262Error();}; assert.throws(Test262Error,function(){[{}[f()]]=i;}); assert.sameValue(n,1); assert.sameValue(m,1);"# = some false := by kernel_rfl

theorem preserve_primitive : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return null;},}; i[Symbol.iterator]=function(){return o;}; assert.throws(ReferenceError,function(){[x=missing]=i;}); assert.sameValue(m,1);"# = some true := by kernel_rfl

theorem preserve_primitive_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;return null;},}; i[Symbol.iterator]=function(){return o;}; assert.throws(TypeError,function(){[x=missing]=i;}); assert.sameValue(m,1);"# = some false := by kernel_rfl

theorem receiver : checked .both false r#"var base,list; var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;base=this;list=arguments;return {};},}; i[Symbol.iterator]=function(){return o;}; [,]=i; assert.sameValue(base,o); assert(!!list); assert.sameValue(list.length,0);"# = some true := by kernel_rfl

theorem receiver_wrong : checked .both false r#"var base,list; var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:n>4};},return(){m+=1;base=this;list=arguments;return {};},}; i[Symbol.iterator]=function(){return o;}; [,]=i; assert.sameValue(base,i); assert(!!list); assert.sameValue(list.length,0);"# = some false := by kernel_rfl

theorem counter_throw : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;if(n===2){throw new Test262Error();}return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; assert.throws(Test262Error,function(){[x,,]=i;}); assert.sameValue(n,2); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem counter_throw_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;if(n===2){throw new Test262Error();}return {done:n>4};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; assert.throws(Test262Error,function(){[x,,]=i;}); assert.sameValue(n,2); assert.sameValue(m,1);"# = some false := by kernel_rfl

theorem empty_non_iterable : checked .both false r#"var s=Symbol(); assert.throws(TypeError,function(){[]=s;});"# = some true := by kernel_rfl

theorem empty_non_iterable_wrong : checked .both false r#"var s=Symbol(); assert.throws(Test262Error,function(){[]=s;});"# = some false := by kernel_rfl

theorem identity : checked .both false r#"var a=Symbol('a'),b=Symbol('a'); var result; result={}=a; assert.sameValue(result,a); assert.notSameValue(a,b);"# = some true := by kernel_rfl

theorem identity_wrong : checked .both false r#"var a=Symbol('a'),b=Symbol('a'); var result; result={}=a; assert.sameValue(result,b); assert.notSameValue(a,b);"# = some false := by kernel_rfl

theorem symbol_rest : checked .both false r#"var a=Symbol(); var obj; 0,{...obj}=a; assert(obj instanceof Object); assert.notSameValue(obj,undefined);"# = some true := by kernel_rfl

theorem symbol_rest_wrong : checked .both false r#"var a=Symbol(); var obj; 0,{...obj}=a; assert(obj instanceof Object); assert.sameValue(obj,undefined);"# = some false := by kernel_rfl

theorem setter_drained : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:true};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; var y=Object.defineProperty({},'a',{set:function(v){throw new Test262Error();}}); assert.throws(Test262Error,function(){[...y.a]=i;}); assert.sameValue(n,1); assert.sameValue(m,0);"# = some true := by kernel_rfl

theorem setter_drained_wrong : checked .both false r#"var n=0,m=0,x; var i={}; var o={next(){n+=1;return {done:true};},return(){m+=1;return {};},}; i[Symbol.iterator]=function(){return o;}; var y=Object.defineProperty({},'a',{set:function(v){throw new Test262Error();}}); assert.throws(Test262Error,function(){[...y.a]=i;}); assert.sameValue(n,1); assert.sameValue(m,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.first
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.first_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.empty
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.empty_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.drain
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.drain_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.drain_count
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.drain_count_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.getter_abrupt
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.getter_abrupt_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.skip_done
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.skip_done_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.throw_close
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.throw_close_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.no_method
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.no_method_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.no_step
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.no_step_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.bad_result
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.bad_result_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.preserve_error
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.preserve_error_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.preserve_primitive
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.preserve_primitive_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.receiver
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.receiver_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.counter_throw
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.counter_throw_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.empty_non_iterable
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.empty_non_iterable_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.identity
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.identity_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.symbol_rest
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.symbol_rest_wrong
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.setter_drained
#print axioms JsProof.Test262.Destructuring.Write.IteratorControls.setter_drained_wrong

end JsProof.Test262.Destructuring.Write.IteratorControls
