import Test262Reflexivity
import Test262IteratorJoin

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorJoin.Checks
open Objects Values




def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepts "assert.sameValue([undefined,'x',null].values().join('!'),'!x!');" = true := by kernel_rfl
example : accepts "assert.sameValue([0,true,'x'].values().join(null),'0nulltruenullx');" = true := by kernel_rfl
example : accepts "assert.sameValue([undefined,'x',null].values().join('!'),'x!');" = false := by kernel_rfl
example : accepts "var it=[].values(); assert.throws(TypeError,function(){it.join.call(1n);});assert.throws(TypeError,function(){it.join.call(Symbol());});" = true := by kernel_rfl

def watch := "var called=false;var coercible={toString:function(){if(called){throw new Test262Error('duplicate');}called=true;return 'p';}};"
example : accepts (watch ++ "assert.sameValue(['b',coercible,undefined].values().join(''),'bp');assert(called);") = true := by kernel_rfl
example : accepts (watch ++ "assert.sameValue(['b','c','d'].values().join(coercible),'bpcpd');assert(called);") = true := by kernel_rfl
example : accepts (watch ++ "assert.sameValue([coercible,coercible].values().join(),'p,p');") = false := by kernel_rfl

def openBad := "var throwy={toString:function(){throw new Test262Error('failed');}};"
def countOnce := "var calledNextCount=0;var calledReturn=false;var it={next:function(){++calledNextCount;if(calledNextCount>4){return {done:true,value:undefined};}return {done:false,value:throwy};},return:function(){calledReturn=true;}};assert.throws(Test262Error,function(){Iterator.prototype.join.call(it);});"
example : accepts (openBad ++ countOnce ++ "assert.sameValue(calledNextCount,1);assert(calledReturn);") = true := by kernel_rfl
example : accepts (openBad ++ countOnce ++ "assert.sameValue(calledNextCount,4);assert(calledReturn);") = false := by kernel_rfl
def badNext := "var gotReturn=false;var it={next:function(){throw new Test262Error('bad advance');},get return(){gotReturn=true;}};assert.throws(Test262Error,function(){Iterator.prototype.join.call(it,'@');});"
example : accepts (badNext ++ "assert.sameValue(gotReturn,false);") = true := by kernel_rfl
example : accepts (badNext ++ "assert.sameValue(gotReturn,true);") = false := by kernel_rfl


def staged := "var effects=[];var separator={toString:function(){effects.push('s');return '#';}};var calledNextCount=0;var it={get next(){effects.push('g');return function(){++calledNextCount;if(calledNextCount===1){return {done:false,value:true};}else if(calledNextCount===2){return {done:false,value:'txt'};}else{return {done:true,value:undefined};}};}};assert.sameValue(Iterator.prototype.join.call(it,separator),'true#txt');assert.sameValue(calledNextCount,3);"
example : accepts (staged ++ "assert.compareArray(effects,['s','g']);") = true := by kernel_rfl
example : accepts (staged ++ "assert.compareArray(effects,['g','s']);") = false := by kernel_rfl

def prior := "var gotNext=false;var calledReturn=false;var it={get next(){gotNext=true;},return:function(){calledReturn=true;}};assert.throws(Test262Error,function(){Iterator.prototype.join.call(it,throwy);});"
example : accepts (openBad ++ prior ++ "assert.sameValue(gotNext,false);assert(calledReturn);") = true := by kernel_rfl
example : accepts (openBad ++ prior ++ "assert.sameValue(gotNext,true);assert(calledReturn);") = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorJoin.passBoth
#print axioms JsProof.Test262.IteratorJoin.Trace.unique
#print axioms JsProof.Objects.Iteration.Join.run_iff
#print axioms JsProof.Objects.Iteration.Join.Executes.minimal

end JsProof.Test262.IteratorJoin.Checks
