import Test262Reflexivity
import Test262AsyncYieldStar
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldStar.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check then return "passed"
  return "failed"

private def src_valid := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem valid : verdict src_valid = "passed" := by kernel_rfl

private def src_firstIgnored := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],'ignored');iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem firstIgnored : verdict src_firstIgnored = "failed" := by kernel_rfl

private def src_secondArgument := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('other').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem secondArgument : verdict src_secondArgument = "failed" := by kernel_rfl

private def src_getterOrder := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'v');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem getterOrder : verdict src_getterOrder = "failed" := by kernel_rfl

private def src_delegateValue := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'end');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem delegateValue : verdict src_delegateValue = "failed" := by kernel_rfl

private def src_differentCount := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,2);"
theorem differentCount : verdict src_differentCount = "failed" := by kernel_rfl

private def src_yieldLine := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield\n*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem yieldLine : verdict src_yieldLine = "unsupported" := by kernel_rfl

private def src_counterLine := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount\n++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem counterLine : verdict src_counterLine = "unsupported" := by kernel_rfl

private def src_incompleteBody := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return false;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem incompleteBody : verdict src_incompleteBody = "unsupported" := by kernel_rfl

private def src_wrongCounter := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==2){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrongCounter : verdict src_wrongCounter = "unsupported" := by kernel_rfl

private def src_wrongArgs := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrongArgs : verdict src_wrongArgs = "unsupported" := by kernel_rfl

private def src_wrongThis := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:obj});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem wrongThis : verdict src_wrongThis = "unsupported" := by kernel_rfl

private def src_missingHandler := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem missingHandler : verdict src_missingHandler = "unsupported" := by kernel_rfl

private def src_thenLine := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v\n=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem thenLine : verdict src_thenLine = "unsupported" := by kernel_rfl

private def src_injectedBody := "var log=[];log.push(1);var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem injectedBody : verdict src_injectedBody = "unsupported" := by kernel_rfl

private def src_trailing := "var log=[];var obj={get [Symbol.iterator](){log.push({name:'s',thisValue:this});return function(){log.push({name:'s!',thisValue:this,args:[...arguments]});var nextCount=0;return{name:'i',get next(){log.push({name:'k',thisValue:this});return function(){log.push({name:'k!',thisValue:this,args:[...arguments]});nextCount++;if(nextCount==1){return{name:'r',get value(){log.push({name:'v',thisValue:this});return'first';},get done(){log.push({name:'d',thisValue:this});return false;}};}return{name:'r',get value(){log.push({name:'v',thisValue:this});return'last';},get done(){log.push({name:'d',thisValue:this});return true;}};};}};};},get [Symbol.asyncIterator](){log.push({name:'a'});return null;}};var callCount=0;async function*gen(){callCount+=1;log.push({name:'b'});var v=yield*obj;log.push({name:'e',value:v});return'end';}var iter=gen();assert.sameValue(log.length,0);iter.next('ignored').then(v=>{assert.sameValue(v.value,'first');assert.sameValue(v.done,false);assert.sameValue(log.length,8);assert.sameValue(log[6].name,'d');assert.sameValue(log[5].args[0],undefined);iter.next('forward').then(v=>{assert.sameValue(v.value,'end');assert.sameValue(v.done,true);assert.sameValue(log.length,12);assert.sameValue(log[6].name,'d');assert.sameValue(log[8].args[0],'forward');assert.sameValue(log[11].value,'last');}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);$DONE();"
theorem trailing : verdict src_trailing = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncYieldStar.Tests

#print axioms JsProof.Test262.AsyncYieldStar.Tokens
#print axioms JsProof.Test262.AsyncYieldStar.Reader
#print axioms JsProof.Test262.AsyncYieldStar.Val
#print axioms JsProof.Test262.AsyncYieldStar.Method
#print axioms JsProof.Test262.AsyncYieldStar.Method.name
#print axioms JsProof.Test262.AsyncYieldStar.Pair
#print axioms JsProof.Test262.AsyncYieldStar.Wrapper
#print axioms JsProof.Test262.AsyncYieldStar.ResultObject
#print axioms JsProof.Test262.AsyncYieldStar.Origin
#print axioms JsProof.Test262.AsyncYieldStar.Setup
#print axioms JsProof.Test262.AsyncYieldStar.Body
#print axioms JsProof.Test262.AsyncYieldStar.Request
#print axioms JsProof.Test262.AsyncYieldStar.Request.input
#print axioms JsProof.Test262.AsyncYieldStar.Reply
#print axioms JsProof.Test262.AsyncYieldStar.Member
#print axioms JsProof.Test262.AsyncYieldStar.Query
#print axioms JsProof.Test262.AsyncYieldStar.Claim
#print axioms JsProof.Test262.AsyncYieldStar.Round
#print axioms JsProof.Test262.AsyncYieldStar.Program
#print axioms JsProof.Test262.AsyncYieldStar.Event
#print axioms JsProof.Test262.AsyncYieldStar.Event.get
#print axioms JsProof.Test262.AsyncYieldStar.Event.call
#print axioms JsProof.Test262.AsyncYieldStar.Event.result
#print axioms JsProof.Test262.AsyncYieldStar.ascii
#print axioms JsProof.Test262.AsyncYieldStar.extra
#print axioms JsProof.Test262.AsyncYieldStar.scan
#print axioms JsProof.Test262.AsyncYieldStar.lexAll
#print axioms JsProof.Test262.AsyncYieldStar.Scanned
#print axioms JsProof.Test262.AsyncYieldStar.scan_sound
#print axioms JsProof.Test262.AsyncYieldStar.Read.text
#print axioms JsProof.Test262.AsyncYieldStar.Read.bool
#print axioms JsProof.Test262.AsyncYieldStar.Read.number
#print axioms JsProof.Test262.AsyncYieldStar.Read.name
#print axioms JsProof.Test262.AsyncYieldStar.Read.label
#print axioms JsProof.Test262.AsyncYieldStar.Read.log
#print axioms JsProof.Test262.AsyncYieldStar.Read.details
#print axioms JsProof.Test262.AsyncYieldStar.Read.getter
#print axioms JsProof.Test262.AsyncYieldStar.Read.result
#print axioms JsProof.Test262.AsyncYieldStar.Read.response
#print axioms JsProof.Test262.AsyncYieldStar.Read.method
#print axioms JsProof.Test262.AsyncYieldStar.Read.times
#print axioms JsProof.Test262.AsyncYieldStar.Read.runMethod
#print axioms JsProof.Test262.AsyncYieldStar.Read.symbol
#print axioms JsProof.Test262.AsyncYieldStar.Read.counter
#print axioms JsProof.Test262.AsyncYieldStar.Read.lead
#print axioms JsProof.Test262.AsyncYieldStar.Read.direct
#print axioms JsProof.Test262.AsyncYieldStar.Read.computed
#print axioms JsProof.Test262.AsyncYieldStar.Read.setup
#print axioms JsProof.Test262.AsyncYieldStar.Read.body
#print axioms JsProof.Test262.AsyncYieldStar.Read.argument
#print axioms JsProof.Test262.AsyncYieldStar.Read.member
#print axioms JsProof.Test262.AsyncYieldStar.Read.query
#print axioms JsProof.Test262.AsyncYieldStar.Read.expected
#print axioms JsProof.Test262.AsyncYieldStar.Read.claim
#print axioms JsProof.Test262.AsyncYieldStar.Read.claims
#print axioms JsProof.Test262.AsyncYieldStar.Read.complete
#print axioms JsProof.Test262.AsyncYieldStar.Read.round
#print axioms JsProof.Test262.AsyncYieldStar.Read.rounds
#print axioms JsProof.Test262.AsyncYieldStar.plan
#print axioms JsProof.Test262.AsyncYieldStar.parse
#print axioms JsProof.Test262.AsyncYieldStar.initial_arguments
#print axioms JsProof.Test262.AsyncYieldStar.key
#print axioms JsProof.Test262.AsyncYieldStar.iteratorKey
#print axioms JsProof.Test262.AsyncYieldStar.textValue
#print axioms JsProof.Test262.AsyncYieldStar.accessor
#print axioms JsProof.Test262.AsyncYieldStar.Setup.source
#print axioms JsProof.Test262.AsyncYieldStar.Setup.iteratorObject
#print axioms JsProof.Test262.AsyncYieldStar.Setup.starter
#print axioms JsProof.Test262.AsyncYieldStar.ResultObject.node
#print axioms JsProof.Test262.AsyncYieldStar.ResultObject.thenable
#print axioms JsProof.Test262.AsyncYieldStar.Invocation
#print axioms JsProof.Test262.AsyncYieldStar.Effects
#print axioms JsProof.Test262.AsyncYieldStar.Heap
#print axioms JsProof.Test262.AsyncYieldStar.Setup.heap
#print axioms JsProof.Test262.AsyncYieldStar.emit
#print axioms JsProof.Test262.AsyncYieldStar.called
#print axioms JsProof.Test262.AsyncYieldStar.claimed
#print axioms JsProof.Test262.AsyncYieldStar.publish
#print axioms JsProof.Test262.AsyncYieldStar.published
#print axioms JsProof.Test262.AsyncYieldStar.first_wins
#print axioms JsProof.Test262.AsyncYieldStar.Answer
#print axioms JsProof.Test262.AsyncYieldStar.property
#print axioms JsProof.Test262.AsyncYieldStar.thenGetter
#print axioms JsProof.Test262.AsyncYieldStar.symbolGetter
#print axioms JsProof.Test262.AsyncYieldStar.getter
#print axioms JsProof.Test262.AsyncYieldStar.iteratorCall
#print axioms JsProof.Test262.AsyncYieldStar.methodCall
#print axioms JsProof.Test262.AsyncYieldStar.resolutionArgs
#print axioms JsProof.Test262.AsyncYieldStar.resolveCall
#print axioms JsProof.Test262.AsyncYieldStar.hooks
#print axioms JsProof.Test262.AsyncYieldStar.read
#print axioms JsProof.Test262.AsyncYieldStar.call
#print axioms JsProof.Test262.AsyncYieldStar.inspect
#print axioms JsProof.Test262.AsyncYieldStar.Binding
#print axioms JsProof.Test262.AsyncYieldStar.acquire
#print axioms JsProof.Test262.AsyncYieldStar.obtain
#print axioms JsProof.Test262.AsyncYieldStar.methodAt
#print axioms JsProof.Test262.AsyncYieldStar.next_cached
#print axioms JsProof.Test262.AsyncYieldStar.invoke
#print axioms JsProof.Test262.AsyncYieldStar.thenableJob
#print axioms JsProof.Test262.AsyncYieldStar.element
#print axioms JsProof.Test262.AsyncYieldStar.typeOf
#print axioms JsProof.Test262.AsyncYieldStar.sizeValue
#print axioms JsProof.Test262.AsyncYieldStar.memberAt
#print axioms JsProof.Test262.AsyncYieldStar.query
#print axioms JsProof.Test262.AsyncYieldStar.same
#print axioms JsProof.Test262.AsyncYieldStar.same_iff
#print axioms JsProof.Test262.AsyncYieldStar.checkClaims
#print axioms JsProof.Test262.AsyncYieldStar.claims_correct
#print axioms JsProof.Test262.AsyncYieldStar.Tag
#print axioms JsProof.Test262.AsyncYieldStar.Job
#print axioms JsProof.Test262.AsyncYieldStar.Tasks
#print axioms JsProof.Test262.AsyncYieldStar.Op
#print axioms JsProof.Test262.AsyncYieldStar.Op.fresh
#print axioms JsProof.Test262.AsyncYieldStar.Active
#print axioms JsProof.Test262.AsyncYieldStar.Phase
#print axioms JsProof.Test262.AsyncYieldStar.Data
#print axioms JsProof.Test262.AsyncYieldStar.Data.running
#print axioms JsProof.Test262.AsyncYieldStar.Data.note
#print axioms JsProof.Test262.AsyncYieldStar.World
#print axioms JsProof.Test262.AsyncYieldStar.Transition
#print axioms JsProof.Test262.AsyncYieldStar.awaited
#print axioms JsProof.Test262.AsyncYieldStar.wrapped
#print axioms JsProof.Test262.AsyncYieldStar.result
#print axioms JsProof.Test262.AsyncYieldStar.forwarded
#print axioms JsProof.Test262.AsyncYieldStar.first_ignored
#print axioms JsProof.Test262.AsyncYieldStar.forwarded_argument
#print axioms JsProof.Test262.AsyncYieldStar.awaitInner
#print axioms JsProof.Test262.AsyncYieldStar.delegate
#print axioms JsProof.Test262.AsyncYieldStar.begin
#print axioms JsProof.Test262.AsyncYieldStar.submit
#print axioms JsProof.Test262.AsyncYieldStar.initial
#print axioms JsProof.Test262.AsyncYieldStar.complete
#print axioms JsProof.Test262.AsyncYieldStar.completeInner
#print axioms JsProof.Test262.AsyncYieldStar.delegateResult
#print axioms JsProof.Test262.AsyncYieldStar.observe
#print axioms JsProof.Test262.AsyncYieldStar.finish
#print axioms JsProof.Test262.AsyncYieldStar.handle
#print axioms JsProof.Test262.AsyncYieldStar.dispatch
#print axioms JsProof.Test262.AsyncYieldStar.next_snapshot
#print axioms JsProof.Test262.AsyncYieldStar.enqueue
#print axioms JsProof.Test262.AsyncYieldStar.Op.apply
#print axioms JsProof.Test262.AsyncYieldStar.issue
#print axioms JsProof.Test262.AsyncYieldStar.send
#print axioms JsProof.Test262.AsyncYieldStar.Program.launch
#print axioms JsProof.Test262.AsyncYieldStar.Program.engine
#print axioms JsProof.Test262.AsyncYieldStar.Program.replay
#print axioms JsProof.Test262.AsyncYieldStar.posted
#print axioms JsProof.Test262.AsyncYieldStar.issued
#print axioms JsProof.Test262.AsyncYieldStar.sent
#print axioms JsProof.Test262.AsyncYieldStar.Mark
#print axioms JsProof.Test262.AsyncYieldStar.label
#print axioms JsProof.Test262.AsyncYieldStar.schedule
#print axioms JsProof.Test262.AsyncYieldStar.Program.order
#print axioms JsProof.Test262.AsyncYieldStar.schedule_length
#print axioms JsProof.Test262.AsyncYieldStar.walk
#print axioms JsProof.Test262.AsyncYieldStar.walk_iff
#print axioms JsProof.Test262.AsyncYieldStar.Program.run
#print axioms JsProof.Test262.AsyncYieldStar.Program.Execution
#print axioms JsProof.Test262.AsyncYieldStar.Program.run_iff
#print axioms JsProof.Test262.AsyncYieldStar.Program.Execution.unique
#print axioms JsProof.Test262.AsyncYieldStar.Program.Execution.budget
#print axioms JsProof.Test262.AsyncYieldStar.Program.Execution.traces
#print axioms JsProof.Test262.AsyncYieldStar.Program.Execution.minimum
#print axioms JsProof.Test262.AsyncYieldStar.Program.argument
#print axioms JsProof.Test262.AsyncYieldStar.Program.arguments
#print axioms JsProof.Test262.AsyncYieldStar.Program.opening
#print axioms JsProof.Test262.AsyncYieldStar.ResultObject.effects
#print axioms JsProof.Test262.AsyncYieldStar.Setup.forward
#print axioms JsProof.Test262.AsyncYieldStar.Program.events
#print axioms JsProof.Test262.AsyncYieldStar.Setup.entry
#print axioms JsProof.Test262.AsyncYieldStar.Setup.resume
#print axioms JsProof.Test262.AsyncYieldStar.Program.effects
#print axioms JsProof.Test262.AsyncYieldStar.Program.replies
#print axioms JsProof.Test262.AsyncYieldStar.acquisitions
#print axioms JsProof.Test262.AsyncYieldStar.lookup_count
#print axioms JsProof.Test262.AsyncYieldStar.Program.Accept
#print axioms JsProof.Test262.AsyncYieldStar.acceptDecidable
#print axioms JsProof.Test262.AsyncYieldStar.Program.check
#print axioms JsProof.Test262.AsyncYieldStar.Program.Passes
#print axioms JsProof.Test262.AsyncYieldStar.Program.check_iff
#print axioms JsProof.Test262.AsyncYieldStar.Post
#print axioms JsProof.Test262.AsyncYieldStar.Program.Passes.evidence
#print axioms JsProof.Test262.AsyncYieldStar.Post.passes
#print axioms JsProof.Test262.AsyncYieldStar.Post.unique
#print axioms JsProof.Test262.AsyncYieldStar.bytes_append
#print axioms JsProof.Test262.AsyncYieldStar.block
#print axioms JsProof.Test262.AsyncYieldStar.combine
#print axioms JsProof.Test262.AsyncYieldStar.scan_extra
#print axioms JsProof.Test262.AsyncYieldStar.Piece
#print axioms JsProof.Test262.AsyncYieldStar.Piece.Verified
#print axioms JsProof.Test262.AsyncYieldStar.Piece.join
#print axioms JsProof.Test262.AsyncYieldStar.final_scan
#print axioms JsProof.Test262.AsyncYieldStar.lexical
#print axioms JsProof.Test262.AsyncYieldStar.Pass
#print axioms JsProof.Test262.AsyncYieldStar.pass
#print axioms JsProof.Test262.AsyncYieldStar.Pass.checked
#print axioms JsProof.Test262.AsyncYieldStar.Pass.evidence
#print axioms JsProof.Test262.AsyncYieldStar.Tests.valid
#print axioms JsProof.Test262.AsyncYieldStar.Tests.firstIgnored
#print axioms JsProof.Test262.AsyncYieldStar.Tests.secondArgument
#print axioms JsProof.Test262.AsyncYieldStar.Tests.getterOrder
#print axioms JsProof.Test262.AsyncYieldStar.Tests.delegateValue
#print axioms JsProof.Test262.AsyncYieldStar.Tests.differentCount
#print axioms JsProof.Test262.AsyncYieldStar.Tests.yieldLine
#print axioms JsProof.Test262.AsyncYieldStar.Tests.counterLine
#print axioms JsProof.Test262.AsyncYieldStar.Tests.incompleteBody
#print axioms JsProof.Test262.AsyncYieldStar.Tests.wrongCounter
#print axioms JsProof.Test262.AsyncYieldStar.Tests.wrongArgs
#print axioms JsProof.Test262.AsyncYieldStar.Tests.wrongThis
#print axioms JsProof.Test262.AsyncYieldStar.Tests.missingHandler
#print axioms JsProof.Test262.AsyncYieldStar.Tests.thenLine
#print axioms JsProof.Test262.AsyncYieldStar.Tests.injectedBody
#print axioms JsProof.Test262.AsyncYieldStar.Tests.trailing
