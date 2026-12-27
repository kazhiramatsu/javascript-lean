import Test262Reflexivity
import Test262AsyncSpread
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSpread.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  if f.check true then return "compare"
  if f.check false then return "passed"
  return "failed"

private def src_dense := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem dense : verdict src_dense = "passed" := by kernel_rfl

private def src_arrayTrailing := "var arr=[1,true,'xy',];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem arrayTrailing : verdict src_arrayTrailing = "passed" := by kernel_rfl

private def src_asi := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3) /*\n*/ assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem asi : verdict src_asi = "passed" := by kernel_rfl

private def src_omittedTail := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false)}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem omittedTail : verdict src_omittedTail = "passed" := by kernel_rfl

private def src_missingIndex := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[8],undefined);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem missingIndex : verdict src_missingIndex = "passed" := by kernel_rfl

private def src_differentLength := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,4);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem differentLength : verdict src_differentLength = "failed" := by kernel_rfl

private def src_differentEntry := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],false);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem differentEntry : verdict src_differentEntry = "failed" := by kernel_rfl

private def src_differentDone := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,true);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem differentDone : verdict src_differentDone = "failed" := by kernel_rfl

private def src_differentCount := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,0);"
theorem differentCount : verdict src_differentCount = "failed" := by kernel_rfl

private def src_reentry := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem reentry : verdict src_reentry = "compare" := by kernel_rfl

private def src_arrayEmpty := "var arr=[];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([]);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem arrayEmpty : verdict src_arrayEmpty = "compare" := by kernel_rfl

private def src_primitives := "var arr=[undefined,null,0,'',false];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([undefined,null,0,'',false]);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem primitives : verdict src_primitives = "compare" := by kernel_rfl

private def src_differentInput := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([2,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem differentInput : verdict src_differentInput = "failed" := by kernel_rfl

private def src_differentArity := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,null,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem differentArity : verdict src_differentArity = "failed" := by kernel_rfl

private def src_spreadOwn := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem spreadOwn : verdict src_spreadOwn = "passed" := by kernel_rfl

private def src_noComma := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem noComma : verdict src_noComma = "passed" := by kernel_rfl

private def src_unusedValue := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({y:null});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem unusedValue : verdict src_unusedValue = "passed" := by kernel_rfl

private def src_lastWins := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({x:6});item.then(({done,value})=>{assert.sameValue(value.x,6);assert.sameValue(value.y,3);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem lastWins : verdict src_lastWins = "passed" := by kernel_rfl

private def src_sameKey := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,x:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({x:6});item.then(({done,value})=>{assert.sameValue(value.x,6);assert.sameValue(value.y,undefined);assert.sameValue(Object.keys(value).length,1);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem sameKey : verdict src_sameKey = "passed" := by kernel_rfl

private def src_wrongIntermediate := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,5);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem wrongIntermediate : verdict src_wrongIntermediate = "failed" := by kernel_rfl

private def src_wrongOverwrite := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,3);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem wrongOverwrite : verdict src_wrongOverwrite = "failed" := by kernel_rfl

private def src_wrongKeys := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,3);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem wrongKeys : verdict src_wrongKeys = "failed" := by kernel_rfl

private def src_wrongYieldCount := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=2; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem wrongYieldCount : verdict src_wrongYieldCount = "unsupported" := by kernel_rfl

private def src_badReceiver := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen.call(null);iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem badReceiver : verdict src_badReceiver = "unsupported" := by kernel_rfl

private def src_brokeYield := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield /*\n*/ [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem brokeYield : verdict src_brokeYield = "unsupported" := by kernel_rfl

private def src_brokeInner := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield\nyield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem brokeInner : verdict src_brokeInner = "unsupported" := by kernel_rfl

private def src_brokeArrow := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})\n=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem brokeArrow : verdict src_brokeArrow = "unsupported" := by kernel_rfl

private def src_brokeAsync := "var callCount=0; async\nfunction *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem brokeAsync : verdict src_brokeAsync = "unsupported" := by kernel_rfl

private def src_brokeASI := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3) assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem brokeASI : verdict src_brokeASI = "unsupported" := by kernel_rfl

private def src_hole := "var arr=[1,,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem hole : verdict src_hole = "unsupported" := by kernel_rfl

private def src_unbound := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem unbound : verdict src_unbound = "unsupported" := by kernel_rfl

private def src_badObserver := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(arr[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem badObserver : verdict src_badObserver = "unsupported" := by kernel_rfl

private def src_noDidFinish := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem noDidFinish : verdict src_noDidFinish = "unsupported" := by kernel_rfl

private def src_noClaim := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem noClaim : verdict src_noClaim = "unsupported" := by kernel_rfl

private def src_noTrace := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem noTrace : verdict src_noTrace = "unsupported" := by kernel_rfl

private def src_noCatch := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);});assert.sameValue(callCount,1);"
theorem noCatch : verdict src_noCatch = "unsupported" := by kernel_rfl

private def src_badSpread := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [.. .yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem badSpread : verdict src_badSpread = "unsupported" := by kernel_rfl

private def src_unknownProp := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({__proto__:null});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem unknownProp : verdict src_unknownProp = "unsupported" := by kernel_rfl

private def src_free := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:other});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem free : verdict src_free = "unsupported" := by kernel_rfl

private def src_getter := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({get x(){return 5;}});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);"
theorem getter : verdict src_getter = "unsupported" := by kernel_rfl

private def src_mixed := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(arr);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);"
theorem mixed : verdict src_mixed = "unsupported" := by kernel_rfl

private def src_trailing := "var callCount=0; async function *gen(){ callCount+=1; yield {...yield,y:3,...yield yield,};} var iter=gen();iter.next();iter.next({x:4});iter.next({x:5});var item=iter.next({y:6});item.then(({done,value})=>{assert.sameValue(value.x,4);assert.sameValue(value.y,6);assert.sameValue(Object.keys(value).length,2);assert.sameValue(done,false);}).then($DONE,$DONE);assert.sameValue(callCount,1);iter.next();"
theorem trailing : verdict src_trailing = "unsupported" := by kernel_rfl

private def src_missingDone := "var arr=[1,true,'xy'];var callCount=0; async function *gen(){ callCount+=1; yield [...yield];} var iter=gen();iter.next(false);var item=iter.next(arr);item.then(({done,value})=>{assert.notSameValue(value,arr);assert(Array.isArray(value));assert.sameValue(value.length,3);assert.sameValue(value[0],1);assert.sameValue(value[1],true);assert.sameValue(value[2],'xy');assert.sameValue(done,false);});assert.sameValue(callCount,1);"
theorem missingDone : verdict src_missingDone = "unsupported" := by kernel_rfl

private def src_extraSignal := "var arr=[1,true,'xy'];var item;var callCount=0; async function *gen(){ callCount+=1; yield [...yield yield];} var iter=gen();iter.next(false); item=iter.next([1,true,'xy']);item.then(({done,value})=>{item=iter.next(value);item.then(({done,value})=>{assert.compareArray(value,arr);assert.sameValue(done,false);}).then($DONE,$DONE);}).catch($DONE);assert.sameValue(callCount,1);$DONE();"
theorem extraSignal : verdict src_extraSignal = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncSpread.Tests

#print axioms JsProof.Test262.AsyncGeneratorForm.block
#print axioms JsProof.Test262.AsyncGeneratorForm.classForm
#print axioms JsProof.Test262.AsyncGeneratorForm.expression
#print axioms JsProof.Test262.AsyncGeneratorForm.declaration
#print axioms JsProof.Test262.AsyncGeneratorForm.generator
#print axioms JsProof.Test262.AsyncGeneratorForm.selection
#print axioms JsProof.Test262.AsyncSpread.Tokens
#print axioms JsProof.Test262.AsyncSpread.Reader
#print axioms JsProof.Test262.AsyncSpread.lexAll
#print axioms JsProof.Test262.AsyncSpread.Key
#print axioms JsProof.Test262.AsyncSpread.Field
#print axioms JsProof.Test262.AsyncSpread.Fields
#print axioms JsProof.Test262.AsyncSpread.Content
#print axioms JsProof.Test262.AsyncSpread.Item
#print axioms JsProof.Test262.AsyncSpread.Item.value
#print axioms JsProof.Test262.AsyncSpread.undef
#print axioms JsProof.Test262.AsyncSpread.Part
#print axioms JsProof.Test262.AsyncSpread.Literal
#print axioms JsProof.Test262.AsyncSpread.Frame
#print axioms JsProof.Test262.AsyncSpread.Pause
#print axioms JsProof.Test262.AsyncSpread.Scene
#print axioms JsProof.Test262.AsyncSpread.Scene.literal
#print axioms JsProof.Test262.AsyncSpread.Scene.arr
#print axioms JsProof.Test262.AsyncSpread.Scene.bridge
#print axioms JsProof.Test262.AsyncSpread.Test
#print axioms JsProof.Test262.AsyncSpread.Program
#print axioms JsProof.Test262.AsyncSpread.Fields.get
#print axioms JsProof.Test262.AsyncSpread.Fields.put
#print axioms JsProof.Test262.AsyncSpread.one
#print axioms JsProof.Test262.AsyncSpread.copyKeys
#print axioms JsProof.Test262.AsyncSpread.collect
#print axioms JsProof.Test262.AsyncSpread.spread
#print axioms JsProof.Test262.AsyncSpread.put_read
#print axioms JsProof.Test262.AsyncSpread.keep_position
#print axioms JsProof.Test262.AsyncSpread.new_position
#print axioms JsProof.Test262.AsyncSpread.copy_one
#print axioms JsProof.Test262.AsyncSpread.array_contents
#print axioms JsProof.Test262.AsyncSpread.spread_array
#print axioms JsProof.Test262.AsyncSpread.spread_one
#print axioms JsProof.Test262.AsyncSpread.advance
#print axioms JsProof.Test262.AsyncSpread.beginBody
#print axioms JsProof.Test262.AsyncSpread.resume
#print axioms JsProof.Test262.AsyncSpread.resumeAll
#print axioms JsProof.Test262.AsyncSpread.literalObject
#print axioms JsProof.Test262.AsyncSpread.literalArray
#print axioms JsProof.Test262.AsyncSpread.nested
#print axioms JsProof.Test262.AsyncSpread.dense
#print axioms JsProof.Test262.AsyncSpread.ordinary
#print axioms JsProof.Test262.AsyncSpread.overwrite
#print axioms JsProof.Test262.AsyncSpread.Request
#print axioms JsProof.Test262.AsyncSpread.Reply
#print axioms JsProof.Test262.AsyncSpread.Reply.wrapper
#print axioms JsProof.Test262.AsyncSpread.enqueue
#print axioms JsProof.Test262.AsyncSpread.Scene.first
#print axioms JsProof.Test262.AsyncSpread.Scene.inputs
#print axioms JsProof.Test262.AsyncSpread.Scene.initial
#print axioms JsProof.Test262.AsyncSpread.Tag
#print axioms JsProof.Test262.AsyncSpread.Job
#print axioms JsProof.Test262.AsyncSpread.Op
#print axioms JsProof.Test262.AsyncSpread.Data
#print axioms JsProof.Test262.AsyncSpread.World
#print axioms JsProof.Test262.AsyncSpread.Transition
#print axioms JsProof.Test262.AsyncSpread.Driver
#print axioms JsProof.Test262.AsyncSpread.awaited
#print axioms JsProof.Test262.AsyncSpread.allocate
#print axioms JsProof.Test262.AsyncSpread.subscriptions
#print axioms JsProof.Test262.AsyncSpread.enter
#print axioms JsProof.Test262.AsyncSpread.launch
#print axioms JsProof.Test262.AsyncSpread.continueQueued
#print axioms JsProof.Test262.AsyncSpread.complete
#print axioms JsProof.Test262.AsyncSpread.delivered
#print axioms JsProof.Test262.AsyncSpread.handoff
#print axioms JsProof.Test262.AsyncSpread.compare
#print axioms JsProof.Test262.AsyncSpread.compare_iff
#print axioms JsProof.Test262.AsyncSpread.lookup
#print axioms JsProof.Test262.AsyncSpread.test
#print axioms JsProof.Test262.AsyncSpread.checkAll
#print axioms JsProof.Test262.AsyncSpread.checkReply
#print axioms JsProof.Test262.AsyncSpread.report
#print axioms JsProof.Test262.AsyncSpread.catchOnly
#print axioms JsProof.Test262.AsyncSpread.notify
#print axioms JsProof.Test262.AsyncSpread.dispatch
#print axioms JsProof.Test262.AsyncSpread.record
#print axioms JsProof.Test262.AsyncSpread.Scene.order
#print axioms JsProof.Test262.AsyncSpread.Scene.replies
#print axioms JsProof.Test262.AsyncSpread.finished
#print axioms JsProof.Test262.AsyncSpread.Scene.accept
#print axioms JsProof.Test262.AsyncSpread.Program.driver
#print axioms JsProof.Test262.AsyncSpread.Program.compareHelper
#print axioms JsProof.Test262.AsyncSpread.Program.check
#print axioms JsProof.Test262.AsyncSpread.Program.Passes
#print axioms JsProof.Test262.AsyncSpread.Consistent
#print axioms JsProof.Test262.AsyncSpread.initial
#print axioms JsProof.Test262.AsyncSpread.continued
#print axioms JsProof.Test262.AsyncSpread.completed
#print axioms JsProof.Test262.AsyncSpread.handed
#print axioms JsProof.Test262.AsyncSpread.dispatch_consistent
#print axioms JsProof.Test262.AsyncSpread.recorded
#print axioms JsProof.Test262.AsyncSpread.Post
#print axioms JsProof.Test262.AsyncSpread.consequence
#print axioms JsProof.Test262.AsyncSpread.exact_fuel
#print axioms JsProof.Test262.AsyncSpread.Program.check_iff
#print axioms JsProof.Test262.AsyncSpread.Program.Passes.execution
#print axioms JsProof.Test262.AsyncSpread.Program.Passes.single
#print axioms JsProof.Test262.AsyncSpread.Read.datum
#print axioms JsProof.Test262.AsyncSpread.Read.key
#print axioms JsProof.Test262.AsyncSpread.Read.field
#print axioms JsProof.Test262.AsyncSpread.Read.object
#print axioms JsProof.Test262.AsyncSpread.Read.items
#print axioms JsProof.Test262.AsyncSpread.Read.array
#print axioms JsProof.Test262.AsyncSpread.Read.prefixArray
#print axioms JsProof.Test262.AsyncSpread.Read.Shape
#print axioms JsProof.Test262.AsyncSpread.Read.nested
#print axioms JsProof.Test262.AsyncSpread.Read.body
#print axioms JsProof.Test262.AsyncSpread.Read.next
#print axioms JsProof.Test262.AsyncSpread.Read.argument
#print axioms JsProof.Test262.AsyncSpread.Read.callback
#print axioms JsProof.Test262.AsyncSpread.Read.scene
#print axioms JsProof.Test262.AsyncSpread.Read.endAssertion
#print axioms JsProof.Test262.AsyncSpread.Read.result
#print axioms JsProof.Test262.AsyncSpread.Read.assertion
#print axioms JsProof.Test262.AsyncSpread.Read.checks
#print axioms JsProof.Test262.AsyncSpread.Read.observes
#print axioms JsProof.Test262.AsyncSpread.Read.program
#print axioms JsProof.Test262.AsyncSpread.advanceJobs
#print axioms JsProof.Test262.AsyncSpread.Scene.beforeCheck
#print axioms JsProof.Test262.AsyncSpread.Scene.checkDest
#print axioms JsProof.Test262.AsyncSpread.Program.boundary
#print axioms JsProof.Test262.AsyncSpread.snapshot
#print axioms JsProof.Test262.AsyncSpread.predicted
#print axioms JsProof.Test262.AsyncSpread.prepare
#print axioms JsProof.Test262.AsyncSpread.produced
#print axioms JsProof.Test262.AsyncSpread.reached
#print axioms JsProof.Test262.AsyncSpread.parse
#print axioms JsProof.Test262.AsyncSpread.Pass
#print axioms JsProof.Test262.AsyncSpread.pass
#print axioms JsProof.Test262.AsyncSpread.Pass.checked
#print axioms JsProof.Test262.AsyncSpread.Pass.evidence
#print axioms JsProof.Test262.AsyncSpread.Tests.dense
#print axioms JsProof.Test262.AsyncSpread.Tests.arrayTrailing
#print axioms JsProof.Test262.AsyncSpread.Tests.asi
#print axioms JsProof.Test262.AsyncSpread.Tests.omittedTail
#print axioms JsProof.Test262.AsyncSpread.Tests.missingIndex
#print axioms JsProof.Test262.AsyncSpread.Tests.differentLength
#print axioms JsProof.Test262.AsyncSpread.Tests.differentEntry
#print axioms JsProof.Test262.AsyncSpread.Tests.differentDone
#print axioms JsProof.Test262.AsyncSpread.Tests.differentCount
#print axioms JsProof.Test262.AsyncSpread.Tests.reentry
#print axioms JsProof.Test262.AsyncSpread.Tests.arrayEmpty
#print axioms JsProof.Test262.AsyncSpread.Tests.primitives
#print axioms JsProof.Test262.AsyncSpread.Tests.differentInput
#print axioms JsProof.Test262.AsyncSpread.Tests.differentArity
#print axioms JsProof.Test262.AsyncSpread.Tests.spreadOwn
#print axioms JsProof.Test262.AsyncSpread.Tests.noComma
#print axioms JsProof.Test262.AsyncSpread.Tests.unusedValue
#print axioms JsProof.Test262.AsyncSpread.Tests.lastWins
#print axioms JsProof.Test262.AsyncSpread.Tests.sameKey
#print axioms JsProof.Test262.AsyncSpread.Tests.wrongIntermediate
#print axioms JsProof.Test262.AsyncSpread.Tests.wrongOverwrite
#print axioms JsProof.Test262.AsyncSpread.Tests.wrongKeys
#print axioms JsProof.Test262.AsyncSpread.Tests.wrongYieldCount
#print axioms JsProof.Test262.AsyncSpread.Tests.badReceiver
#print axioms JsProof.Test262.AsyncSpread.Tests.brokeYield
#print axioms JsProof.Test262.AsyncSpread.Tests.brokeInner
#print axioms JsProof.Test262.AsyncSpread.Tests.brokeArrow
#print axioms JsProof.Test262.AsyncSpread.Tests.brokeAsync
#print axioms JsProof.Test262.AsyncSpread.Tests.brokeASI
#print axioms JsProof.Test262.AsyncSpread.Tests.hole
#print axioms JsProof.Test262.AsyncSpread.Tests.unbound
#print axioms JsProof.Test262.AsyncSpread.Tests.badObserver
#print axioms JsProof.Test262.AsyncSpread.Tests.noDidFinish
#print axioms JsProof.Test262.AsyncSpread.Tests.noClaim
#print axioms JsProof.Test262.AsyncSpread.Tests.noTrace
#print axioms JsProof.Test262.AsyncSpread.Tests.noCatch
#print axioms JsProof.Test262.AsyncSpread.Tests.badSpread
#print axioms JsProof.Test262.AsyncSpread.Tests.unknownProp
#print axioms JsProof.Test262.AsyncSpread.Tests.free
#print axioms JsProof.Test262.AsyncSpread.Tests.getter
#print axioms JsProof.Test262.AsyncSpread.Tests.mixed
#print axioms JsProof.Test262.AsyncSpread.Tests.trailing
#print axioms JsProof.Test262.AsyncSpread.Tests.missingDone
#print axioms JsProof.Test262.AsyncSpread.Tests.extraSignal
