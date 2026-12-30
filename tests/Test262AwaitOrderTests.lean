import Test262AwaitOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AwaitOrder.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (Mode.counter [] [[]]).events = [.callThen,.other,.resume,
  .other,.callThen,.other,.resume,.verify,.done] := by kernel_rfl
example : (Mode.patched 7 []).events = [.resume,.other,.verify,.done] := by kernel_rfl
example : (Mode.synchronous 7 []).events = [.resume,.other,.verify,.done] := by kernel_rfl
example : (Mode.counter [] [[],[]]).events.length = 13 := by kernel_rfl
example : fulfilled (({} : Async.State Tag).alloc) 1 = false := by kernel_rfl
example : encode [65] 42 = some [65,52,50] := by kernel_rfl
example : encode [] 1000000 = none := by kernel_rfl
example : (Item.plusValue []).render (.counter [] []) = none := by kernel_rfl
example : inspect "let thenCallCount=0;const value=6;const actual=[];const expected=['S0','X='+value,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(...args){thenCallCount++;Promise.prototype.then.apply(this,args);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,0,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some true := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = some true := by kernel_rfl
example : inspect "const value=6;const actual=[];const expected=['X=6','S0','S1',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){await pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some true := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,1,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some true := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2','S4','S5','Z3=3',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);actual.push('Z3='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,3,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');}).then(function(){actual.push('S4');}).then(function(){actual.push('S5');});" = some true := by kernel_rfl
example : inspect "let thenCallCount=0;const value=42;const actual=[];const expected=['S0','X='+value,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(...args){thenCallCount++;Promise.prototype.then.apply(this,args);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,0,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some true := by kernel_rfl
example : inspect "const value=27;const actual=[];const expected=['X=27','S0','S1',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){await pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some true := by kernel_rfl
example : inspect "let thenCallCount=0;const value=6;const actual=[];const expected=['S0','X='+value,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(...args){thenCallCount++;Promise.prototype.then.apply(this,args);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,1,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const value=6;const actual=[];const expected=['S0','X='+value,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(...args){thenCallCount++;Promise.prototype.then.apply(this,[]);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,0,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const value=6;const actual=[];const expected=['S0','X='+value,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(args){thenCallCount++;Promise.prototype.then.apply(this,args);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,0,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const value=6;const actual=[];const expected=['S0','X='+actual,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(...args){thenCallCount++;Promise.prototype.then.apply(this,args);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,0,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const value=6;const actual=[];const expected=['S0','Y='+value,'S1',];\nconst patched=Promise.resolve(value);patched.then=function(...args){thenCallCount++;Promise.prototype.then.apply(this,args);};\nasync function trigger(){actual.push('X='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,0,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,1,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=1',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','S3',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount\n++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync/**/\nfunction trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;reject(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions());then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = none := by kernel_rfl
example : inspect "const value=6;const actual=[];const expected=['S0','X=6','S1',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){await pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some false := by kernel_rfl
example : inspect "const value=6;const actual=[];const expected=['X=6','S0','S1',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = none := by kernel_rfl
example : inspect "const value=6;const actual=[];const expected=['X=6','S0','S1',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){await pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve(4);}).then(function(){actual.push('S1');});" = none := by kernel_rfl
example : inspect "const value=6;const actual=[];const expected=['X=6','S0','S1','X',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){await pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some false := by kernel_rfl
example : inspect "const value=6;const actual=[];const expected=['X=6','S0','S1',];\nfunction pushAwaitSync(value){actual.push('X='+value);}\nasync function trigger(){await pushAwaitSync(value);}\nfunction checkAssertions(){assert.compareArray(actual,actual,'seq');}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = none := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','X1','Z1=1',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,1,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1'+value,'Z1=1','S2','S3','Z2=2',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,2,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');});" = some false := by kernel_rfl
example : inspect "let thenCallCount=0;const actual=[];const expected=['S0','S1','Z1=1','S2','S3','Z2=2','S4','S3','Z3=3',];\nconst patched={};patched.then=function(fulfill,reject){thenCallCount++;fulfill(thenCallCount);};\nasync function trigger(){actual.push('Z1='+await patched);actual.push('Z2='+await patched);actual.push('Z3='+await patched);}\nfunction checkAssertions(){assert.compareArray(actual,expected,'seq');assert.sameValue(thenCallCount,3,'n')}\ntrigger().then(checkAssertions).then($DONE,$DONE);\nnew Promise(function(resolve){actual.push('S0');resolve();}).then(function(){actual.push('S1');}).then(function(){actual.push('S2');}).then(function(){actual.push('S3');}).then(function(){actual.push('S4');}).then(function(){actual.push('S5');});" = some false := by kernel_rfl

end JsProof.Test262.AwaitOrder.Tests

#print axioms JsProof.Test262.AwaitOrder.Event
#print axioms JsProof.Test262.AwaitOrder.Mode
#print axioms JsProof.Test262.AwaitOrder.Mode.valueOf
#print axioms JsProof.Test262.AwaitOrder.Mode.calls
#print axioms JsProof.Test262.AwaitOrder.Mode.request
#print axioms JsProof.Test262.AwaitOrder.Mode.labels
#print axioms JsProof.Test262.AwaitOrder.weave
#print axioms JsProof.Test262.AwaitOrder.Mode.events
#print axioms JsProof.Test262.AwaitOrder.blocks
#print axioms JsProof.Test262.AwaitOrder.Mode.capacity
#print axioms JsProof.Test262.AwaitOrder.Item
#print axioms JsProof.Test262.AwaitOrder.Program
#print axioms JsProof.Test262.AwaitOrder.digits
#print axioms JsProof.Test262.AwaitOrder.forty_two
#print axioms JsProof.Test262.AwaitOrder.spells
#print axioms JsProof.Test262.AwaitOrder.decimal
#print axioms JsProof.Test262.AwaitOrder.encode
#print axioms JsProof.Test262.AwaitOrder.encoded
#print axioms JsProof.Test262.AwaitOrder.Item.render
#print axioms JsProof.Test262.AwaitOrder.expected
#print axioms JsProof.Test262.AwaitOrder.strings
#print axioms JsProof.Test262.AwaitOrder.Compared
#print axioms JsProof.Test262.AwaitOrder.arrays
#print axioms JsProof.Test262.AwaitOrder.thenKey
#print axioms JsProof.Test262.AwaitOrder.ctorKey
#print axioms JsProof.Test262.AwaitOrder.prototype
#print axioms JsProof.Test262.AwaitOrder.original
#print axioms JsProof.Test262.AwaitOrder.patched
#print axioms JsProof.Test262.AwaitOrder.built
#print axioms JsProof.Test262.AwaitOrder.changed
#print axioms JsProof.Test262.AwaitOrder.Patched
#print axioms JsProof.Test262.AwaitOrder.installed
#print axioms JsProof.Test262.AwaitOrder.bypass
#print axioms JsProof.Test262.AwaitOrder.plain
#print axioms JsProof.Test262.AwaitOrder.slot
#print axioms JsProof.Test262.AwaitOrder.withoutMethod
#print axioms JsProof.Test262.AwaitOrder.Ordinary
#print axioms JsProof.Test262.AwaitOrder.installed_ordinary
#print axioms JsProof.Test262.AwaitOrder.checked_then
#print axioms JsProof.Test262.AwaitOrder.Prepared
#print axioms JsProof.Test262.AwaitOrder.prepared
#print axioms JsProof.Test262.AwaitOrder.Tag
#print axioms JsProof.Test262.AwaitOrder.Job
#print axioms JsProof.Test262.AwaitOrder.Ops
#print axioms JsProof.Test262.AwaitOrder.event
#print axioms JsProof.Test262.AwaitOrder.Data
#print axioms JsProof.Test262.AwaitOrder.State
#print axioms JsProof.Test262.AwaitOrder.Task
#print axioms JsProof.Test262.AwaitOrder.register
#print axioms JsProof.Test262.AwaitOrder.initial
#print axioms JsProof.Test262.AwaitOrder.begin
#print axioms JsProof.Test262.AwaitOrder.start
#print axioms JsProof.Test262.AwaitOrder.nextWait
#print axioms JsProof.Test262.AwaitOrder.continueAt
#print axioms JsProof.Test262.AwaitOrder.failed
#print axioms JsProof.Test262.AwaitOrder.verify
#print axioms JsProof.Test262.AwaitOrder.act
#print axioms JsProof.Test262.AwaitOrder.react
#print axioms JsProof.Test262.AwaitOrder.counts
#print axioms JsProof.Test262.AwaitOrder.fulfilled
#print axioms JsProof.Test262.AwaitOrder.accept
#print axioms JsProof.Test262.AwaitOrder.driver
#print axioms JsProof.Test262.AwaitOrder.approved
#print axioms JsProof.Test262.AwaitOrder.complete
#print axioms JsProof.Test262.AwaitOrder.startup
#print axioms JsProof.Test262.AwaitOrder.history
#print axioms JsProof.Test262.AwaitOrder.Ended
#print axioms JsProof.Test262.AwaitOrder.ended
#print axioms JsProof.Test262.AwaitOrder.Ended.length
#print axioms JsProof.Test262.AwaitOrder.Ended.budget
#print axioms JsProof.Test262.AwaitOrder.approved_iff
#print axioms JsProof.Test262.AwaitOrder.native_order
#print axioms JsProof.Test262.AwaitOrder.thenable_order
#print axioms JsProof.Test262.AwaitOrder.synchronous_order
#print axioms JsProof.Test262.AwaitOrder.lex
#print axioms JsProof.Test262.AwaitOrder.scanned
#print axioms JsProof.Test262.AwaitOrder.number
#print axioms JsProof.Test262.AwaitOrder.item
#print axioms JsProof.Test262.AwaitOrder.items
#print axioms JsProof.Test262.AwaitOrder.callPush
#print axioms JsProof.Test262.AwaitOrder.endCall
#print axioms JsProof.Test262.AwaitOrder.awaitPush
#print axioms JsProof.Test262.AwaitOrder.later
#print axioms JsProof.Test262.AwaitOrder.trigger
#print axioms JsProof.Test262.AwaitOrder.beforeTrigger
#print axioms JsProof.Test262.AwaitOrder.bump
#print axioms JsProof.Test262.AwaitOrder.native
#print axioms JsProof.Test262.AwaitOrder.custom
#print axioms JsProof.Test262.AwaitOrder.direct
#print axioms JsProof.Test262.AwaitOrder.choose
#print axioms JsProof.Test262.AwaitOrder.check
#print axioms JsProof.Test262.AwaitOrder.chain
#print axioms JsProof.Test262.AwaitOrder.pushText
#print axioms JsProof.Test262.AwaitOrder.branches
#print axioms JsProof.Test262.AwaitOrder.side
#print axioms JsProof.Test262.AwaitOrder.constant
#print axioms JsProof.Test262.AwaitOrder.parse
#print axioms JsProof.Test262.AwaitOrder.Observed
#print axioms JsProof.Test262.AwaitOrder.evaluated
#print axioms JsProof.Test262.AwaitOrder.Pass
#print axioms JsProof.Test262.AwaitOrder.verified
#print axioms JsProof.Test262.AwaitOrder.Pass.replay
#print axioms JsProof.Test262.AwaitOrder.Pass.executes
