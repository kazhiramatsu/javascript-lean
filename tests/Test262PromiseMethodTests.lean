import Test262Reflexivity
import Test262PromiseMethod
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseMethod.Tests


private def read (raw : String) : Option Program := do
  let .ok ts := lexAll raw | none
  parse ts

private def status (src : String) (helpers : Bool) (budget : Nat) : Option Async.Verdict := do
  let p ← read src
  return (← p.run helpers budget).verdict

-- These are exact job counts. An insufficient budget gives no verdict.
private def observed (src : String) (helpers : Bool) (n : Nat) : Option Async.Verdict :=
  if n > 0 && (status src helpers (n-1)).isSome then none else status src helpers n

theorem primitive :
    observed "Promise.resolve().then($DONE);"
      false 1 = some .complete := by kernel_rfl

theorem primitiveReject :
    observed "Promise.reject(7).catch(function (e) { assert.sameValue(e,7); $DONE(); });"
      false 1 = some .complete := by kernel_rfl

theorem identity :
    observed "var obj={}; Promise.resolve(obj).then().then(function(x){assert.sameValue(x,obj);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem thrower :
    observed "var obj={}; Promise.reject(obj).then(null,17).catch(function(x){assert.sameValue(x,obj);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem argumentShadows :
    observed "var x=1;Promise.resolve(2).then(function(x){assert.sameValue(x,2);assert.sameValue(arguments.length,1);$DONE();});"
      false 1 = some .complete := by kernel_rfl

theorem forward :
    observed "var q=Promise.resolve(7);Promise.resolve().then(function(){return q;}).then(function(x){assert.sameValue(x,7);$DONE();});"
      false 4 = some .complete := by kernel_rfl

theorem forwardRejection :
    observed "var q=Promise.reject(7);Promise.resolve().then(function(){return q;}).catch(function(x){assert.sameValue(x,7);$DONE();});"
      false 4 = some .complete := by kernel_rfl

theorem resolveReuses :
    observed "var q=Promise.resolve(7);var p=Promise.resolve(q);assert.sameValue(p,q);p.then(function(x){assert.sameValue(x,7);$DONE();});"
      false 1 = some .complete := by kernel_rfl

theorem rejectIdentity :
    observed "var q=Promise.resolve(7);Promise.reject(q).catch(function(x){assert.sameValue(x,q);$DONE();});"
      false 1 = some .complete := by kernel_rfl

theorem resolverOrder :
    observed "new Promise(function(a,b){a(2);b(3);a(4);throw 5;}).then(function(v){assert.sameValue(v,2);$DONE();});"
      false 1 = some .complete := by kernel_rfl

theorem resolveLate :
    observed "var done,fail;var p=new Promise(function(a,b){done=a;fail=b;});p.then(function(v){assert.sameValue(v,2);$DONE();});done(2);fail(3);done(4);"
      false 1 = some .complete := by kernel_rfl

theorem rejectLate :
    observed "var done,fail;var p=new Promise(function(a,b){done=a;fail=b;});p.catch(function(v){assert.sameValue(v,3);$DONE();});fail(3);done(4);"
      false 1 = some .complete := by kernel_rfl

theorem thenGetter :
    observed "var err={};var q=Object.defineProperty({},'then',{get:function(){throw err;}});Promise.resolve(q).catch(function(e){assert.sameValue(e,err);$DONE();});"
      false 1 = some .complete := by kernel_rfl

theorem self :
    observed "var p;p=Promise.resolve().then(function(){return p;});p.catch(function(e){assert(!!(e instanceof TypeError));$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem resolveSelf :
    observed "var done;var p=new Promise(function(r){done=r;});Object.defineProperty(p,'then',{get:function(){throw 4;}});done(p);Promise.resolve().then($DONE);"
      false 1 = some .unhandled := by kernel_rfl

theorem synchronousSelf :
    observed "var done;var p=new Promise(function(r){done=r;});p.catch(function(e){assert(!!(e instanceof TypeError));$DONE();});Object.defineProperty(p,'then',{get:function(){throw 4;}});done(p);"
      false 1 = some .complete := by kernel_rfl

theorem snapshot :
    observed "var q={then:function(a,b){assert.sameValue(this,q);a(7);b(8);throw 9;}};var p=Promise.resolve(q);q.then=function(a){a(8);};p.then(function(v){assert.sameValue(v,7);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem pendingWon :
    observed "var q={then:function(a,b){a(7);b(8);}};new Promise(function(r,s){r(q);s(9);}).then(function(v){assert.sameValue(v,7);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem resolvePending :
    observed "var a;var p=new Promise(function(r){a=r;});new Promise(function(r,s){r(p);s(9);}).then(function(v){assert.sameValue(v,7);$DONE();});a(7);"
      false 3 = some .complete := by kernel_rfl

theorem throwBeforeCall :
    observed "var q={then:function(){throw 8;}};Promise.resolve(q).catch(function(e){assert.sameValue(e,8);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem thenException :
    observed "Promise.resolve().then(function(){throw 5;}).catch(function(e){assert.sameValue(e,5);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem catchException :
    observed "Promise.reject(5).catch(function(e){throw e;}).catch(function(e){assert.sameValue(e,5);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem finallyZero :
    observed "Promise.resolve(2).finally(function(x){assert.sameValue(x,undefined);assert.sameValue(arguments.length,0);return 7;}).then(function(v){assert.sameValue(v,2);$DONE();});"
      false 5 = some .complete := by kernel_rfl

theorem finallyReason :
    observed "Promise.reject(2).finally(function(){return 7;}).catch(function(v){assert.sameValue(v,2);$DONE();});"
      false 5 = some .complete := by kernel_rfl

theorem finallyThrow :
    observed "Promise.reject(2).finally(function(){throw 7;}).catch(function(v){assert.sameValue(v,7);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem finallyReplace :
    observed "var q=Promise.reject(7);Promise.resolve(2).finally(function(){return q;}).catch(function(v){assert.sameValue(v,7);$DONE();});"
      false 5 = some .complete := by kernel_rfl

theorem finallyAbsent :
    observed "Promise.reject(2).finally(null).catch(function(v){assert.sameValue(v,2);$DONE();});"
      false 2 = some .complete := by kernel_rfl

theorem pendingAtSuccess :
    observed "var p=new Promise(function(){});p.then($DONE);Promise.resolve().then($DONE);"
      false 1 = some .complete := by kernel_rfl

theorem fifoWave :
    observed "var sequence=[];var p=Promise.resolve();p.then(function(){sequence.push(2);});p.then(function(){sequence.push(3);checkSequence(sequence);$DONE();});sequence.push(1);"
      true 2 = some .complete := by kernel_rfl

theorem thenReceiver :
    observed "var sequence=[];var q={then:function(a){assert.sameValue(this,q);sequence.push(2);a(3);}};Promise.resolve(q).then(function(x){sequence.push(x);checkSequence(sequence);$DONE();});sequence.push(1);"
      true 2 = some .complete := by kernel_rfl

theorem finallyWrapper :
    observed "var sequence=[];var q=Promise.resolve(2);q.then=function(){sequence.push(2);return Promise.prototype.then.apply(this,arguments);};Promise.resolve(4).finally(function(){sequence.push(1);return q;}).then(function(v){assert.sameValue(v,4);checkSequence(sequence);$DONE();});"
      true 5 = some .complete := by kernel_rfl

theorem pending :
    observed "new Promise(function(){}).then($DONE);"
      false 0 = some .missing := by kernel_rfl

theorem missing :
    observed "Promise.resolve(0).then(function(x){return x;});"
      false 1 = some .missing := by kernel_rfl

theorem duplicate :
    observed "Promise.resolve().then(function(){$DONE();$DONE();});"
      false 1 = some .duplicate := by kernel_rfl

theorem twice :
    observed "var p=Promise.resolve();p.then($DONE);p.then($DONE);"
      false 2 = some .duplicate := by kernel_rfl

theorem failure :
    observed "Promise.resolve(7).then($DONE);"
      false 1 = some .failure := by kernel_rfl

theorem lateUnhandled :
    observed "Promise.resolve().then(function(){$DONE();throw 1;});"
      false 1 = some .unhandled := by kernel_rfl

theorem failedCheck :
    observed "Promise.resolve(1).then(function(x){assert.sameValue(x,2);}).catch(function(){$DONE();});"
      false 2 = some .assertion := by kernel_rfl

theorem failedOrder :
    observed "var sequence=[];Promise.resolve().then(function(){sequence.push(2);checkSequence(sequence);}).catch(function(){$DONE();});"
      true 2 = some .assertion := by kernel_rfl

theorem ignoredAfterAdoption :
    observed "var q=new Promise(function(){});new Promise(function(r,s){r(q);s(8);}).catch($DONE);"
      false 1 = some .missing := by kernel_rfl

-- Unsupported syntax, unsupported evaluations and absent required helpers.
theorem noSequence :
    status "var sequence=[];sequence.push(1);checkSequence(sequence);Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem thenConstructor :
    status "Promise.resolve(1).constructor.then($DONE);" false 64 = none := by kernel_rfl

theorem unknownHead :
    status "p.then($DONE);" false 64 = none := by kernel_rfl

theorem unknownVar :
    status "Promise.resolve(x).then($DONE);" false 64 = none := by kernel_rfl

theorem unknownThen :
    status "Promise.resolve().then(function(x){return arbitrary;}).then($DONE);" false 64 = none := by kernel_rfl

theorem shadowPromise :
    status "var Promise=1;Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem shadowAssert :
    status "var assert=1;Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem shadowHelper :
    status "var checkSequence=1;Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem shadowGlobal :
    status "var print=1;Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem shadowDone :
    status "Promise.resolve().then(function($DONE){$DONE();});" false 64 = none := by kernel_rfl

theorem shadowArgs :
    status "Promise.resolve().then(function(arguments){$DONE();});" false 64 = none := by kernel_rfl

theorem shadowReceiver :
    status "var x=2;new Promise(function(x){x(x);}).then($DONE);" false 64 = none := by kernel_rfl

theorem shadowSave :
    status "var x;new Promise(function(x,y){x=y;}).then($DONE);" false 64 = none := by kernel_rfl

theorem dupeArgs :
    status "new Promise(function(x,x){x();}).then($DONE);" false 64 = none := by kernel_rfl

theorem returnSplit :
    status "Promise.resolve().then(function(){return\n7;}).then($DONE);" false 64 = none := by kernel_rfl

theorem throwSplit :
    status "Promise.resolve().then(function(){throw/*\n*/7;}).then($DONE);" false 64 = none := by kernel_rfl

theorem wrappedSplit :
    status "var p=Promise.resolve();var sequence=[];p.then=function(){sequence.push(1);return\nPromise.prototype.then.apply(this,arguments);};p.then($DONE);" false 64 = none := by kernel_rfl

theorem tokenSplit :
    status "Promise.resolve().then(function(x){if(x ! == 1){$DONE('bad');return;}$DONE();});" false 64 = none := by kernel_rfl

theorem constructorWrite :
    status "var p=Promise.resolve();p.constructor=1;p.then($DONE);" false 64 = none := by kernel_rfl

theorem receiverMismatch :
    status "var q={then:function(r){assert.sameValue(this,{});r();}};Promise.resolve(q).then($DONE);" false 64 = none := by kernel_rfl

theorem directCustomThen :
    status "var p=Promise.resolve();p.then=function(r){r();};p.then($DONE);" false 64 = none := by kernel_rfl

theorem protoWrite :
    status "Promise.prototype.then=function(r){r();};Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem repeatedWrite :
    status "var q=1;q=2;Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem wrongGetter :
    status "var q={};Object.defineProperty(q,'other',{get:function(){throw 7;}});Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem unsafeNumber :
    status "Promise.resolve(999999999999999999999).then($DONE);" false 64 = none := by kernel_rfl

theorem trailingCode :
    status "Promise.resolve().then($DONE);ignored();" false 64 = none := by kernel_rfl

theorem undeclared :
    status "var resolve;new Promise(function(a){saved=a;});Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

theorem unsupportedCallback :
    status "Promise.resolve().then(function(x){$DONE();alert(1);});" false 64 = none := by kernel_rfl

theorem rejectedGetter :
    status "var q={};Object.defineProperty(q,'then',{get:function(){return 7;}});Promise.resolve().then($DONE);" false 64 = none := by kernel_rfl

-- A dead branch must still have valid lexical boundaries.
theorem attachedDot :
    status "Promise.resolve().then($DONE,function(){if(1.constructor !== TypeError){$DONE('bad');return;}});" false 64 = none := by kernel_rfl

theorem separatedDot :
    observed "Promise.resolve().then($DONE,function(){if(1 .constructor !== TypeError){$DONE('bad');return;}});" false 1 = some .complete := by kernel_rfl

-- A concrete refutation applies to every successful replay budget.
theorem pending_refuted :
    ¬ (Program.mk [.chain (.construct []) [.thenPair .done .absent] none]).Passes false := by
  let p : Program := ⟨[.chain (.construct []) [.thenPair .done .absent] none]⟩
  have done : (p.run false 0).map World.verdict = some .missing := by unfold p; kernel_rfl
  cases h : p.run false 0 with
  | none => rw [h] at done; cases done
  | some t =>
    apply Program.refute h
    intro good
    rw [h,Option.map_some,t.verdict_iff.mpr good] at done
    cases done

end JsProof.Test262.PromiseMethod.Tests
#print axioms JsProof.Test262.PromiseMethod.Expr
#print axioms JsProof.Test262.PromiseMethod.undefined
#print axioms JsProof.Test262.PromiseMethod.Test
#print axioms JsProof.Test262.PromiseMethod.Command
#print axioms JsProof.Test262.PromiseMethod.Handler
#print axioms JsProof.Test262.PromiseMethod.Link
#print axioms JsProof.Test262.PromiseMethod.Call
#print axioms JsProof.Test262.PromiseMethod.Head
#print axioms JsProof.Test262.PromiseMethod.Statement
#print axioms JsProof.Test262.PromiseMethod.Program
#print axioms JsProof.Test262.PromiseMethod.Pair
#print axioms JsProof.Test262.PromiseMethod.Binding
#print axioms JsProof.Test262.PromiseMethod.Method
#print axioms JsProof.Test262.PromiseMethod.Then
#print axioms JsProof.Test262.PromiseMethod.Tag
#print axioms JsProof.Test262.PromiseMethod.Job
#print axioms JsProof.Test262.PromiseMethod.Event
#print axioms JsProof.Test262.PromiseMethod.World
#print axioms JsProof.Test262.PromiseMethod.lookup
#print axioms JsProof.Test262.PromiseMethod.World.log
#print axioms JsProof.Test262.PromiseMethod.World.bind
#print axioms JsProof.Test262.PromiseMethod.World.put
#print axioms JsProof.Test262.PromiseMethod.World.read
#print axioms JsProof.Test262.PromiseMethod.World.getThen
#print axioms JsProof.Test262.PromiseMethod.World.original
#print axioms JsProof.Test262.PromiseMethod.number
#print axioms JsProof.Test262.PromiseMethod.Frame
#print axioms JsProof.Test262.PromiseMethod.World.eval
#print axioms JsProof.Test262.PromiseMethod.successive
#print axioms JsProof.Test262.PromiseMethod.strictEqual
#print axioms JsProof.Test262.PromiseMethod.World.test
#print axioms JsProof.Test262.PromiseMethod.World.append
#print axioms JsProof.Test262.PromiseMethod.World.report
#print axioms JsProof.Test262.PromiseMethod.World.check
#print axioms JsProof.Test262.PromiseMethod.World.issue
#print axioms JsProof.Test262.PromiseMethod.World.pair
#print axioms JsProof.Test262.PromiseMethod.World.fresh
#print axioms JsProof.Test262.PromiseMethod.World.allocate
#print axioms JsProof.Test262.PromiseMethod.World.claim
#print axioms JsProof.Test262.PromiseMethod.World.settle
#print axioms JsProof.Test262.PromiseMethod.World.listen
#print axioms JsProof.Test262.PromiseMethod.deferredJob
#print axioms JsProof.Test262.PromiseMethod.World.defer
#print axioms JsProof.Test262.PromiseMethod.World.newTypeError
#print axioms JsProof.Test262.PromiseMethod.World.readThen
#print axioms JsProof.Test262.PromiseMethod.World.finish
#print axioms JsProof.Test262.PromiseMethod.World.attempt
#print axioms JsProof.Test262.PromiseMethod.World.invoke
#print axioms JsProof.Test262.PromiseMethod.World.verify
#print axioms JsProof.Test262.PromiseMethod.World.verifyReceiver
#print axioms JsProof.Test262.PromiseMethod.calls
#print axioms JsProof.Test262.PromiseMethod.immediate
#print axioms JsProof.Test262.PromiseMethod.start
#print axioms JsProof.Test262.PromiseMethod.native
#print axioms JsProof.Test262.PromiseMethod.assimilate
#print axioms JsProof.Test262.PromiseMethod.forward
#print axioms JsProof.Test262.PromiseMethod.value
#print axioms JsProof.Test262.PromiseMethod.failed
#print axioms JsProof.Test262.PromiseMethod.body
#print axioms JsProof.Test262.PromiseMethod.callback
#print axioms JsProof.Test262.PromiseMethod.respond
#print axioms JsProof.Test262.PromiseMethod.beforeThen
#print axioms JsProof.Test262.PromiseMethod.cleaned
#print axioms JsProof.Test262.PromiseMethod.cleanup
#print axioms JsProof.Test262.PromiseMethod.restore
#print axioms JsProof.Test262.PromiseMethod.reaction
#print axioms JsProof.Test262.PromiseMethod.handle
#print axioms JsProof.Test262.PromiseMethod.pop
#print axioms JsProof.Test262.PromiseMethod.engine
#print axioms JsProof.Test262.PromiseMethod.connect
#print axioms JsProof.Test262.PromiseMethod.chain
#print axioms JsProof.Test262.PromiseMethod.install
#print axioms JsProof.Test262.PromiseMethod.allowed
#print axioms JsProof.Test262.PromiseMethod.execute
#print axioms JsProof.Test262.PromiseMethod.scriptRun
#print axioms JsProof.Test262.PromiseMethod.Program.launch
#print axioms JsProof.Test262.PromiseMethod.Program.run
#print axioms JsProof.Test262.PromiseMethod.World.observed
#print axioms JsProof.Test262.PromiseMethod.World.verdict
#print axioms JsProof.Test262.PromiseMethod.Program.check
#print axioms JsProof.Test262.PromiseMethod.Tokens
#print axioms JsProof.Test262.PromiseMethod.Reader
#print axioms JsProof.Test262.PromiseMethod.extra
#print axioms JsProof.Test262.PromiseMethod.scan
#print axioms JsProof.Test262.PromiseMethod.lexAll
#print axioms JsProof.Test262.PromiseMethod.Scanned
#print axioms JsProof.Test262.PromiseMethod.scan_sound
#print axioms JsProof.Test262.PromiseMethod.take
#print axioms JsProof.Test262.PromiseMethod.sameLine
#print axioms JsProof.Test262.PromiseMethod.variableName
#print axioms JsProof.Test262.PromiseMethod.Scope
#print axioms JsProof.Test262.PromiseMethod.Scope.free
#print axioms JsProof.Test262.PromiseMethod.variableId
#print axioms JsProof.Test262.PromiseMethod.literal
#print axioms JsProof.Test262.PromiseMethod.expr
#print axioms JsProof.Test262.PromiseMethod.argument
#print axioms JsProof.Test262.PromiseMethod.message
#print axioms JsProof.Test262.PromiseMethod.checkTest
#print axioms JsProof.Test262.PromiseMethod.pushValue
#print axioms JsProof.Test262.PromiseMethod.block
#print axioms JsProof.Test262.PromiseMethod.formals
#print axioms JsProof.Test262.PromiseMethod.readCall
#print axioms JsProof.Test262.PromiseMethod.executor
#print axioms JsProof.Test262.PromiseMethod.condition
#print axioms JsProof.Test262.PromiseMethod.command
#print axioms JsProof.Test262.PromiseMethod.handler
#print axioms JsProof.Test262.PromiseMethod.oneHandler
#print axioms JsProof.Test262.PromiseMethod.link
#print axioms JsProof.Test262.PromiseMethod.links
#print axioms JsProof.Test262.PromiseMethod.readHead
#print axioms JsProof.Test262.PromiseMethod.readChain
#print axioms JsProof.Test262.PromiseMethod.getter
#print axioms JsProof.Test262.PromiseMethod.poison
#print axioms JsProof.Test262.PromiseMethod.wrapper
#print axioms JsProof.Test262.PromiseMethod.initializer
#print axioms JsProof.Test262.PromiseMethod.declarator
#print axioms JsProof.Test262.PromiseMethod.declarations
#print axioms JsProof.Test262.PromiseMethod.statement
#print axioms JsProof.Test262.PromiseMethod.statements
#print axioms JsProof.Test262.PromiseMethod.parse
#print axioms JsProof.Test262.PromiseMethod.wins
#print axioms JsProof.Test262.PromiseMethod.pushes
#print axioms JsProof.Test262.PromiseMethod.wins_append
#print axioms JsProof.Test262.PromiseMethod.pushes_append
#print axioms JsProof.Test262.PromiseMethod.used
#print axioms JsProof.Test262.PromiseMethod.used_le
#print axioms JsProof.Test262.PromiseMethod.newly_used
#print axioms JsProof.Test262.PromiseMethod.Record
#print axioms JsProof.Test262.PromiseMethod.World.record
#print axioms JsProof.Test262.PromiseMethod.Delta
#print axioms JsProof.Test262.PromiseMethod.Block
#print axioms JsProof.Test262.PromiseMethod.Segment
#print axioms JsProof.Test262.PromiseMethod.Delta.refl
#print axioms JsProof.Test262.PromiseMethod.Delta.trans
#print axioms JsProof.Test262.PromiseMethod.Block.trans
#print axioms JsProof.Test262.PromiseMethod.Delta.winners
#print axioms JsProof.Test262.PromiseMethod.Segment.refl
#print axioms JsProof.Test262.PromiseMethod.Segment.issue
#print axioms JsProof.Test262.PromiseMethod.Segment.allocate
#print axioms JsProof.Test262.PromiseMethod.Segment.object
#print axioms JsProof.Test262.PromiseMethod.Segment.host
#print axioms JsProof.Test262.PromiseMethod.Segment.report
#print axioms JsProof.Test262.PromiseMethod.Segment.check
#print axioms JsProof.Test262.PromiseMethod.Segment.log
#print axioms JsProof.Test262.PromiseMethod.Segment.claim
#print axioms JsProof.Test262.PromiseMethod.Segment.push
#print axioms JsProof.Test262.PromiseMethod.Segment.put
#print axioms JsProof.Test262.PromiseMethod.Segment.eval
#print axioms JsProof.Test262.PromiseMethod.Segment.test
#print axioms JsProof.Test262.PromiseMethod.Segment.verify
#print axioms JsProof.Test262.PromiseMethod.Segment.receiver
#print axioms JsProof.Test262.PromiseMethod.Segment.append
#print axioms JsProof.Test262.PromiseMethod.Segment.settle
#print axioms JsProof.Test262.PromiseMethod.Segment.listen
#print axioms JsProof.Test262.PromiseMethod.Segment.defer
#print axioms JsProof.Test262.PromiseMethod.Segment.readThen
#print axioms JsProof.Test262.PromiseMethod.Segment.self
#print axioms JsProof.Test262.PromiseMethod.Segment.finish
#print axioms JsProof.Test262.PromiseMethod.Segment.attempt
#print axioms JsProof.Test262.PromiseMethod.Segment.invoke
#print axioms JsProof.Test262.PromiseMethod.Segment.calls
#print axioms JsProof.Test262.PromiseMethod.Delta.kept
#print axioms JsProof.Test262.PromiseMethod.committed
#print axioms JsProof.Test262.PromiseMethod.ignored
#print axioms JsProof.Test262.PromiseMethod.resolve_once
#print axioms JsProof.Test262.PromiseMethod.reused
#print axioms JsProof.Test262.PromiseMethod.settled_now
#print axioms JsProof.Test262.PromiseMethod.reject_now
#print axioms JsProof.Test262.PromiseMethod.self_resolution
#print axioms JsProof.Test262.PromiseMethod.nonScalar
#print axioms JsProof.Test262.PromiseMethod.get_after_claim
#print axioms JsProof.Test262.PromiseMethod.callable_then
#print axioms JsProof.Test262.PromiseMethod.getter_throws
#print axioms JsProof.Test262.PromiseMethod.Segment.immediate
#print axioms JsProof.Test262.PromiseMethod.Segment.beforeThen
#print axioms JsProof.Test262.PromiseMethod.Segment.body
#print axioms JsProof.Test262.PromiseMethod.Segment.callback
#print axioms JsProof.Test262.PromiseMethod.Segment.respond
#print axioms JsProof.Test262.PromiseMethod.Segment.cleaned
#print axioms JsProof.Test262.PromiseMethod.Segment.cleanup
#print axioms JsProof.Test262.PromiseMethod.Segment.reaction
#print axioms JsProof.Test262.PromiseMethod.Segment.native
#print axioms JsProof.Test262.PromiseMethod.Segment.assimilate
#print axioms JsProof.Test262.PromiseMethod.Segment.job
#print axioms JsProof.Test262.PromiseMethod.Segment.start
#print axioms JsProof.Test262.PromiseMethod.Segment.connect
#print axioms JsProof.Test262.PromiseMethod.Segment.chain
#print axioms JsProof.Test262.PromiseMethod.Segment.execute
#print axioms JsProof.Test262.PromiseMethod.Segment.script
#print axioms JsProof.Test262.PromiseMethod.job_effects
#print axioms JsProof.Test262.PromiseMethod.job_promises
#print axioms JsProof.Test262.PromiseMethod.settled
#print axioms JsProof.Test262.PromiseMethod.fifo
#print axioms JsProof.Test262.PromiseMethod.later_ignored
#print axioms JsProof.Test262.PromiseMethod.script_effects
#print axioms JsProof.Test262.PromiseMethod.host_events
#print axioms JsProof.Test262.PromiseMethod.Measured
#print axioms JsProof.Test262.PromiseMethod.measured
#print axioms JsProof.Test262.PromiseMethod.cleanup_throw
#print axioms JsProof.Test262.PromiseMethod.cleanup_restore
#print axioms JsProof.Test262.PromiseMethod.cleanup_replace
#print axioms JsProof.Test262.PromiseMethod.cleanup_zero
#print axioms JsProof.Test262.PromiseMethod.handler_one
#print axioms JsProof.Test262.PromiseMethod.Accepted
#print axioms JsProof.Test262.PromiseMethod.World.verdict_iff
#print axioms JsProof.Test262.PromiseMethod.Execution
#print axioms JsProof.Test262.PromiseMethod.Program.Passes
#print axioms JsProof.Test262.PromiseMethod.Program.sound
#print axioms JsProof.Test262.PromiseMethod.Program.checked
#print axioms JsProof.Test262.PromiseMethod.Execution.deterministic
#print axioms JsProof.Test262.PromiseMethod.Program.refute
#print axioms JsProof.Test262.PromiseMethod.Execution.replay
#print axioms JsProof.Test262.PromiseMethod.Execution.notifications
#print axioms JsProof.Test262.PromiseMethod.failed_check_sticks
#print axioms JsProof.Test262.PromiseMethod.duplicate_sticks
#print axioms JsProof.Test262.PromiseMethod.Post
#print axioms JsProof.Test262.PromiseMethod.Execution.effects
#print axioms JsProof.Test262.PromiseMethod.Program.postcondition
#print axioms JsProof.Test262.PromiseMethod.Pass
#print axioms JsProof.Test262.PromiseMethod.pass
#print axioms JsProof.Test262.PromiseMethod.Pass.effects
#print axioms JsProof.Test262.PromiseMethod.Tests.primitive
#print axioms JsProof.Test262.PromiseMethod.Tests.primitiveReject
#print axioms JsProof.Test262.PromiseMethod.Tests.identity
#print axioms JsProof.Test262.PromiseMethod.Tests.thrower
#print axioms JsProof.Test262.PromiseMethod.Tests.argumentShadows
#print axioms JsProof.Test262.PromiseMethod.Tests.forward
#print axioms JsProof.Test262.PromiseMethod.Tests.forwardRejection
#print axioms JsProof.Test262.PromiseMethod.Tests.resolveReuses
#print axioms JsProof.Test262.PromiseMethod.Tests.rejectIdentity
#print axioms JsProof.Test262.PromiseMethod.Tests.resolverOrder
#print axioms JsProof.Test262.PromiseMethod.Tests.resolveLate
#print axioms JsProof.Test262.PromiseMethod.Tests.rejectLate
#print axioms JsProof.Test262.PromiseMethod.Tests.thenGetter
#print axioms JsProof.Test262.PromiseMethod.Tests.self
#print axioms JsProof.Test262.PromiseMethod.Tests.resolveSelf
#print axioms JsProof.Test262.PromiseMethod.Tests.synchronousSelf
#print axioms JsProof.Test262.PromiseMethod.Tests.snapshot
#print axioms JsProof.Test262.PromiseMethod.Tests.pendingWon
#print axioms JsProof.Test262.PromiseMethod.Tests.resolvePending
#print axioms JsProof.Test262.PromiseMethod.Tests.throwBeforeCall
#print axioms JsProof.Test262.PromiseMethod.Tests.thenException
#print axioms JsProof.Test262.PromiseMethod.Tests.catchException
#print axioms JsProof.Test262.PromiseMethod.Tests.finallyZero
#print axioms JsProof.Test262.PromiseMethod.Tests.finallyReason
#print axioms JsProof.Test262.PromiseMethod.Tests.finallyThrow
#print axioms JsProof.Test262.PromiseMethod.Tests.finallyReplace
#print axioms JsProof.Test262.PromiseMethod.Tests.finallyAbsent
#print axioms JsProof.Test262.PromiseMethod.Tests.pendingAtSuccess
#print axioms JsProof.Test262.PromiseMethod.Tests.fifoWave
#print axioms JsProof.Test262.PromiseMethod.Tests.thenReceiver
#print axioms JsProof.Test262.PromiseMethod.Tests.finallyWrapper
#print axioms JsProof.Test262.PromiseMethod.Tests.pending
#print axioms JsProof.Test262.PromiseMethod.Tests.missing
#print axioms JsProof.Test262.PromiseMethod.Tests.duplicate
#print axioms JsProof.Test262.PromiseMethod.Tests.twice
#print axioms JsProof.Test262.PromiseMethod.Tests.failure
#print axioms JsProof.Test262.PromiseMethod.Tests.lateUnhandled
#print axioms JsProof.Test262.PromiseMethod.Tests.failedCheck
#print axioms JsProof.Test262.PromiseMethod.Tests.failedOrder
#print axioms JsProof.Test262.PromiseMethod.Tests.ignoredAfterAdoption
#print axioms JsProof.Test262.PromiseMethod.Tests.noSequence
#print axioms JsProof.Test262.PromiseMethod.Tests.thenConstructor
#print axioms JsProof.Test262.PromiseMethod.Tests.unknownHead
#print axioms JsProof.Test262.PromiseMethod.Tests.unknownVar
#print axioms JsProof.Test262.PromiseMethod.Tests.unknownThen
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowPromise
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowAssert
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowHelper
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowGlobal
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowDone
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowArgs
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowReceiver
#print axioms JsProof.Test262.PromiseMethod.Tests.shadowSave
#print axioms JsProof.Test262.PromiseMethod.Tests.dupeArgs
#print axioms JsProof.Test262.PromiseMethod.Tests.returnSplit
#print axioms JsProof.Test262.PromiseMethod.Tests.throwSplit
#print axioms JsProof.Test262.PromiseMethod.Tests.wrappedSplit
#print axioms JsProof.Test262.PromiseMethod.Tests.tokenSplit
#print axioms JsProof.Test262.PromiseMethod.Tests.constructorWrite
#print axioms JsProof.Test262.PromiseMethod.Tests.receiverMismatch
#print axioms JsProof.Test262.PromiseMethod.Tests.directCustomThen
#print axioms JsProof.Test262.PromiseMethod.Tests.protoWrite
#print axioms JsProof.Test262.PromiseMethod.Tests.repeatedWrite
#print axioms JsProof.Test262.PromiseMethod.Tests.wrongGetter
#print axioms JsProof.Test262.PromiseMethod.Tests.unsafeNumber
#print axioms JsProof.Test262.PromiseMethod.Tests.trailingCode
#print axioms JsProof.Test262.PromiseMethod.Tests.undeclared
#print axioms JsProof.Test262.PromiseMethod.Tests.unsupportedCallback
#print axioms JsProof.Test262.PromiseMethod.Tests.rejectedGetter
#print axioms JsProof.Test262.PromiseMethod.Tests.attachedDot
#print axioms JsProof.Test262.PromiseMethod.Tests.separatedDot
#print axioms JsProof.Test262.PromiseMethod.Tests.pending_refuted
