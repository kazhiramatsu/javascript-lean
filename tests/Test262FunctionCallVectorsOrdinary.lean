import Test262FunctionCallVectors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionCallVectors.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionCallVectors.lexAll s | none
  let c ← FunctionCallVectors.parse ts
  return FunctionCallVectors.check c

theorem periodic : checked r#"function fun(){}var global=this;assert.sameValue(Function.prototype.call.length,1);var nonfuns=[2.5,true,{}];for(var i=0,sz=nonfuns.length;i<sz;i++){var f=function(){Function.prototype.call.apply(nonfuns[i]);};var msg='test';assert.throws(TypeError,f,msg);}function none(){assert.sameValue(this,global,'ok');assert.sameValue(arguments.length,0,'ok');}none.call(null);var seenThis;function strictNone(){'use strict';assert.sameValue(this,seenThis,'ok');assert.sameValue(arguments.length,0,'ok');}seenThis=-1;strictNone.call(-1);var seenThisBox,args;function some(){assert.sameValue(this instanceof seenThisBox,true,'ok'+seenThisBox);assert.sameValue(this.valueOf(),seenThis,'ok');assert.sameValue(arguments.length,args.length,'ok');for(var i=0;i<args.length;i++)assert.sameValue(arguments[i],args[i],'ok'+i);}seenThis=4;seenThisBox=Number;args=[1.5,undefined];some.call(4,1.5,undefined);var obj={};seenThis=obj;seenThisBox=Object;args=[obj];some.call(obj,obj);function strictSome(){'use strict';assert.sameValue(this,seenThis,'ok');assert.sameValue(arguments.length,args.length,'ok');for(var i=0;i<args.length;i++)assert.sameValue(arguments[i],args[i],'ok'+i);}seenThis=NaN;args=[1.5,undefined];strictSome.call(NaN,1.5,undefined);"# = some true := by kernel_rfl
theorem signed_zero : checked r#"function fun(){}var global=this;assert.sameValue(Function.prototype.call.length,1);var nonfuns=[2.5,true,{}];for(var i=0,sz=nonfuns.length;i<sz;i++){var f=function(){Function.prototype.call.apply(nonfuns[i]);};var msg='test';assert.throws(TypeError,f,msg);}function none(){assert.sameValue(this,global,'ok');assert.sameValue(arguments.length,0,'ok');}none.call(null);var seenThis;function strictNone(){'use strict';assert.sameValue(this,seenThis,'ok');assert.sameValue(arguments.length,0,'ok');}seenThis=-1;strictNone.call(-1);var seenThisBox,args;function some(){assert.sameValue(this instanceof seenThisBox,true,'ok'+seenThisBox);assert.sameValue(this.valueOf(),seenThis,'ok');assert.sameValue(arguments.length,args.length,'ok');for(var i=0;i<args.length;i++)assert.sameValue(arguments[i],args[i],'ok'+i);}seenThis=false;seenThisBox=Boolean;args=[-0];some.call(false,-0);var obj={};seenThis=obj;seenThisBox=Object;args=[obj];some.call(obj,obj);function strictSome(){'use strict';assert.sameValue(this,seenThis,'ok');assert.sameValue(arguments.length,args.length,'ok');for(var i=0;i<args.length;i++)assert.sameValue(arguments[i],args[i],'ok'+i);}seenThis=NaN;args=[-0];strictSome.call(NaN,-0);"# = some true := by kernel_rfl
theorem orientation : checked r#"function fun(){}var global=this;assert.sameValue(Function.prototype.call.length,1);var nonfuns=[2.5,true,{}];for(var i=0,sz=nonfuns.length;i<sz;i++){var f=function(){Function.prototype.call.apply(nonfuns[i]);};var msg='test';assert.throws(TypeError,f,msg);}function none(){assert.sameValue(this,global,'ok');assert.sameValue(arguments.length,0,'ok');}none.call(null);var seenThis;function strictNone(){'use strict';assert.sameValue(this,seenThis,'ok');assert.sameValue(arguments.length,0,'ok');}seenThis=-1;strictNone.call(-1);var seenThisBox,args;function some(){assert.sameValue(this instanceof seenThisBox,true,'ok'+seenThisBox);assert.sameValue(this.valueOf(),seenThis,'ok');assert.sameValue(arguments.length,args.length,'ok');for(var i=0;i<args.length;i++)assert.sameValue(arguments[i],args[i],'ok'+i);}seenThis='hey';seenThisBox=String;args=[NaN,undefined,NaN];some.call('hey',NaN,undefined,NaN);var obj={};seenThis=obj;seenThisBox=Object;args=[obj];some.call(obj,obj);function strictSome(){'use strict';assert.sameValue(this,seenThis,'ok');assert.sameValue(arguments.length,args.length,'ok');for(var i=0;i<args.length;i++)assert.sameValue(arguments[i],args[i],'ok'+i);}seenThis=NaN;args=[NaN,undefined,NaN];strictSome.call(NaN,NaN,undefined,NaN);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionCallVectors.Ordinary.periodic
#print axioms JsProof.Test262.FunctionCallVectors.Ordinary.signed_zero
#print axioms JsProof.Test262.FunctionCallVectors.Ordinary.orientation

end JsProof.Test262.FunctionCallVectors.Ordinary
