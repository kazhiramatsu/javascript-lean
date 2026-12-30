import Test262AsyncSelfWait
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncSelfWait.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : schedule 1 = [.runDelay,.pass,.adopt,.relay,.compare,.finish] := by kernel_rfl
example : schedule 0 = [.runDelay,.adopt,.relay,.compare,.finish] := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = some true := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<0;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = some true := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<1;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = some true := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<257;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<=4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,1,'n')}).then(realDone,realDone);" = some false := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0 globalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;} function delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return\nneverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){throw 1;}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then(realDone,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect "var realDone=$DONE;var doneCalls=0\nglobalThis.$DONE=function(){doneCalls++;}\nfunction delay(){var later=Promise.resolve();for(var i=0;i<4;i\n++){later=later.then();}return later;}(async function(){var neverSettlingThenable={then:function(){}};const p=assert.throwsAsync(TypeError,function(){return neverSettlingThenable});assert(p instanceof Promise,'p');p.then($DONE,$DONE);})().then(delay,delay).then(function(){assert.sameValue(doneCalls,0,'n')}).then(realDone,realDone);" = none := by kernel_rfl
example : approved fixed = true := fixed_approved
example : (⟨99,0⟩ : Program).iterations ≠ fixed.iterations := by decide
example : (⟨101,0⟩ : Program).iterations ≠ fixed.iterations := by decide

end JsProof.Test262.AsyncSelfWait.Tests

#print axioms JsProof.Test262.AsyncSelfWait.PendingState
#print axioms JsProof.Test262.AsyncSelfWait.request
#print axioms JsProof.Test262.AsyncSelfWait.waiting
#print axioms JsProof.Test262.AsyncSelfWait.silent
#print axioms JsProof.Test262.AsyncSelfWait.Silent
#print axioms JsProof.Test262.AsyncSelfWait.silent_iff
#print axioms JsProof.Test262.AsyncSelfWait.Silent.stable
#print axioms JsProof.Test262.AsyncSelfWait.isolate
#print axioms JsProof.Test262.AsyncSelfWait.Prefix
#print axioms JsProof.Test262.AsyncSelfWait.isolated
#print axioms JsProof.Test262.AsyncSelfWait.Label
#print axioms JsProof.Test262.AsyncSelfWait.State
#print axioms JsProof.Test262.AsyncSelfWait.Program
#print axioms JsProof.Test262.AsyncSelfWait.attach
#print axioms JsProof.Test262.AsyncSelfWait.begin
#print axioms JsProof.Test262.AsyncSelfWait.links
#print axioms JsProof.Test262.AsyncSelfWait.Links
#print axioms JsProof.Test262.AsyncSelfWait.linked
#print axioms JsProof.Test262.AsyncSelfWait.Links.unchanged
#print axioms JsProof.Test262.AsyncSelfWait.delay
#print axioms JsProof.Test262.AsyncSelfWait.registered
#print axioms JsProof.Test262.AsyncSelfWait.resume
#print axioms JsProof.Test262.AsyncSelfWait.identity
#print axioms JsProof.Test262.AsyncSelfWait.comparison
#print axioms JsProof.Test262.AsyncSelfWait.Mark
#print axioms JsProof.Test262.AsyncSelfWait.mark
#print axioms JsProof.Test262.AsyncSelfWait.schedule
#print axioms JsProof.Test262.AsyncSelfWait.length
#print axioms JsProof.Test262.AsyncSelfWait.follow
#print axioms JsProof.Test262.AsyncSelfWait.Ordered
#print axioms JsProof.Test262.AsyncSelfWait.ordered
#print axioms JsProof.Test262.AsyncSelfWait.Ordered.fifo
#print axioms JsProof.Test262.AsyncSelfWait.Ordered.unchanged
#print axioms JsProof.Test262.AsyncSelfWait.attached
#print axioms JsProof.Test262.AsyncSelfWait.started
#print axioms JsProof.Test262.AsyncSelfWait.Ordered.finalCount
#print axioms JsProof.Test262.AsyncSelfWait.includes
#print axioms JsProof.Test262.AsyncSelfWait.Final
#print axioms JsProof.Test262.AsyncSelfWait.runFrom
#print axioms JsProof.Test262.AsyncSelfWait.run
#print axioms JsProof.Test262.AsyncSelfWait.ExecutionFrom
#print axioms JsProof.Test262.AsyncSelfWait.executed_from
#print axioms JsProof.Test262.AsyncSelfWait.Execution
#print axioms JsProof.Test262.AsyncSelfWait.executed
#print axioms JsProof.Test262.AsyncSelfWait.Execution.checkpoint
#print axioms JsProof.Test262.AsyncSelfWait.Runs
#print axioms JsProof.Test262.AsyncSelfWait.approved
#print axioms JsProof.Test262.AsyncSelfWait.complete
#print axioms JsProof.Test262.AsyncSelfWait.approved_iff
#print axioms JsProof.Test262.AsyncSelfWait.segment
#print axioms JsProof.Test262.AsyncSelfWait.join
#print axioms JsProof.Test262.AsyncSelfWait.prefixJobs
#print axioms JsProof.Test262.AsyncSelfWait.finalJobs
#print axioms JsProof.Test262.AsyncSelfWait.seed
#print axioms JsProof.Test262.AsyncSelfWait.finishable
#print axioms JsProof.Test262.AsyncSelfWait.fixed
#print axioms JsProof.Test262.AsyncSelfWait.Table
#print axioms JsProof.Test262.AsyncSelfWait.history
#print axioms JsProof.Test262.AsyncSelfWait.records
#print axioms JsProof.Test262.AsyncSelfWait.frontier
#print axioms JsProof.Test262.AsyncSelfWait.initial
#print axioms JsProof.Test262.AsyncSelfWait.first
#print axioms JsProof.Test262.AsyncSelfWait.registered_all
#print axioms JsProof.Test262.AsyncSelfWait.step11
#print axioms JsProof.Test262.AsyncSelfWait.step22
#print axioms JsProof.Test262.AsyncSelfWait.step33
#print axioms JsProof.Test262.AsyncSelfWait.step44
#print axioms JsProof.Test262.AsyncSelfWait.step55
#print axioms JsProof.Test262.AsyncSelfWait.step66
#print axioms JsProof.Test262.AsyncSelfWait.step77
#print axioms JsProof.Test262.AsyncSelfWait.step88
#print axioms JsProof.Test262.AsyncSelfWait.step99
#print axioms JsProof.Test262.AsyncSelfWait.parts
#print axioms JsProof.Test262.AsyncSelfWait.route
#print axioms JsProof.Test262.AsyncSelfWait.finished
#print axioms JsProof.Test262.AsyncSelfWait.certified
#print axioms JsProof.Test262.AsyncSelfWait.fixed_approved
#print axioms JsProof.Test262.AsyncSelfWait.uninterrupted
#print axioms JsProof.Test262.AsyncSelfWait.scan
#print axioms JsProof.Test262.AsyncSelfWait.lex
#print axioms JsProof.Test262.AsyncSelfWait.Decode.setup
#print axioms JsProof.Test262.AsyncSelfWait.Decode.delay
#print axioms JsProof.Test262.AsyncSelfWait.Decode.spy
#print axioms JsProof.Test262.AsyncSelfWait.Decode.watch
#print axioms JsProof.Test262.AsyncSelfWait.parse
#print axioms JsProof.Test262.AsyncSelfWait.Pass
#print axioms JsProof.Test262.AsyncSelfWait.verified
#print axioms JsProof.Test262.AsyncSelfWait.Pass.replay
