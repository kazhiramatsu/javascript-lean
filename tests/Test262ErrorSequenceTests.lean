import Test262ErrorSequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErrorSequence.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "var case1=Symbol();assert.throws(TypeError,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive](){return Symbol();},toString(){throw new Test262Error();},valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{new AggregateError([],case2);},'test');" = some true := by kernel_rfl
example : inspect false "var case1={[Symbol.toPrimitive](){throw new Test262Error();},toString(){throw 'a';}, valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive]:undefined,toString(){throw new Test262Error();},valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case2);},'test');var case3={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{new AggregateError([],case3);},'test');" = some true := by kernel_rfl
example : inspect false "var message='m';var options;options=new Proxy({},{has(target,prop){if(prop==='cause'){throw new Test262Error('first');} return prop in target;},});assert.throws(Test262Error,function(){new Error(message,options);},'caught'); options={get cause(){throw new Test262Error('second');},};assert.throws(Test262Error,function(){new Error(message,options);},'caught');" = some true := by kernel_rfl
example : inspect true "var message='m';var cause={message:'c'};var sequence=[];new Error({toString(){sequence.push('a');return message;},},{get cause(){sequence.push('b');return cause;},},);assert.compareArray(sequence,['a','b'],'trace');" = some true := by kernel_rfl
example : inspect false "var message='m';var cause={message:'c'};var sequence=[];new Error({toString(){sequence.push('a');return message;},},{get cause(){sequence.push('b');return cause;},},);assert.compareArray(sequence,['a','b'],'trace');" = some false := by kernel_rfl
example : inspect true "var case1={[Symbol.toPrimitive](){throw new Test262Error();},toString(){throw 'a';}, valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive]:undefined,toString(){throw new Test262Error();},valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case2);},'test');var case3={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{new AggregateError([],case3);},'test');" = some false := by kernel_rfl
example : inspect true "var message='m';var cause={message:'c'};var sequence=[];new Error({toString(){sequence.push('a');return message;},},{get cause(){sequence.push('b');return cause;},},);assert.compareArray(sequence,['b','a'],'trace');" = some false := by kernel_rfl
example : inspect true "var message='m';var cause={message:'c'};var sequence=[];new Error({toString(){sequence.push('a');return cause;},},{get cause(){sequence.push('b');return cause;},},);assert.compareArray(sequence,['a','b'],'trace');" = none := by kernel_rfl
example : inspect true "var message='m';var cause={message:'c'};var sequence=[];new Error({toString(){sequence.push('a');return\nmessage;},},{get cause(){sequence.push('b');return cause;},},);assert.compareArray(sequence,['a','b'],'trace');" = none := by kernel_rfl
example : inspect false "var case1=Symbol();assert.throws(Test262Error,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive](){return Symbol();},toString(){throw new Test262Error();},valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{new AggregateError([],case2);},'test');" = some false := by kernel_rfl
example : inspect false "var case1={[Symbol.toPrimitive](){throw new Test262Error();},toString(){throw 'a';}, valueOf(){throw 'b';}};assert.throws(TypeError,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive]:undefined,toString(){throw new Test262Error();},valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case2);},'test');var case3={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{new AggregateError([],case3);},'test');" = some false := by kernel_rfl
example : inspect false "var case1={[Symbol.toPrimitive](){throw new Test262Error();},toString(){throw\n'a';}, valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive]:undefined,toString(){throw new Test262Error();},valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case2);},'test');var case3={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{new AggregateError([],case3);},'test');" = none := by kernel_rfl
example : inspect false "var case1={[Symbol.toPrimitive](){throw/*\n*/new Test262Error();},toString(){throw 'a';}, valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive]:undefined,toString(){throw new Test262Error();},valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new AggregateError([],case2);},'test');var case3={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{new AggregateError([],case3);},'test');" = none := by kernel_rfl
example : inspect false "var message='m';var options;options=new Proxy({},{has(target,prop){if(prop==='cause'){throw new Test262Error('first');} return prop in prop;},});assert.throws(Test262Error,function(){new Error(message,options);},'caught'); options={get cause(){throw new Test262Error('second');},};assert.throws(Test262Error,function(){new Error(message,options);},'caught');" = none := by kernel_rfl
example : inspect false "var message='m';var options;options=new Proxy({},{get(target,prop){if(prop==='cause'){throw new Test262Error('first');} return prop in target;},});assert.throws(Test262Error,function(){new Error(message,options);},'caught'); options={get cause(){throw new Test262Error('second');},};assert.throws(Test262Error,function(){new Error(message,options);},'caught');" = none := by kernel_rfl
example : inspect false "var message='m';var options;options=new Proxy({},{has(target,prop){if(prop==='cause'){throw new Test262Error('first');} return\nprop in target;},});assert.throws(Test262Error,function(){new Error(message,options);},'caught'); options={get cause(){throw new Test262Error('second');},};assert.throws(Test262Error,function(){new Error(message,options);},'caught');" = none := by kernel_rfl
example : inspect false "var case1=Symbol();assert.throws(TypeError,()\n=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive](){return Symbol();},toString(){throw new Test262Error();},valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{new AggregateError([],case2);},'test');" = none := by kernel_rfl
example : inspect false "var case1=Symbol();assert.throws(TypeError,()=>{new AggregateError([],case1);},'test');var case2={[Symbol.toPrimitive](){return\nSymbol();},toString(){throw new Test262Error();},valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{new AggregateError([],case2);},'test');" = none := by kernel_rfl
example : inspect false "var message='m';var options;options=new Proxy({},{has(target,prop){if(prop==='cause'){throw new Test262Error('first');} return prop in target;},});assert.throws(Test262Error,function(){new Error(message,options);},'caught'); options={get cause(){throw new Test262Error('second');},};assert.throws(Test262Error,function(){new Error(message,options);},'caught');x;" = none := by kernel_rfl
example : inspect false "var case1=Symbol();assert.throws(TypeError,()=>{new AggregateError([],case2);},'test');var case2={[Symbol.toPrimitive](){return Symbol();},toString(){throw new Test262Error();},valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{new AggregateError([],case2);},'test');" = none := by kernel_rfl

end JsProof.Test262.ErrorSequence.Tests

#print axioms JsProof.Test262.ErrorSequence.V
#print axioms JsProof.Test262.ErrorSequence.Finish
#print axioms JsProof.Test262.ErrorSequence.afterMessage
#print axioms JsProof.Test262.ErrorSequence.phases
#print axioms JsProof.Test262.ErrorSequence.Completed
#print axioms JsProof.Test262.ErrorSequence.phases_iff
#print axioms JsProof.Test262.ErrorSequence.no_options_or_iterator
#print axioms JsProof.Test262.ErrorSequence.no_options_or_iterator_typeError
#print axioms JsProof.Test262.ErrorSequence.no_iterator
#print axioms JsProof.Test262.ErrorSequence.invoke
#print axioms JsProof.Test262.ErrorSequence.allocated
#print axioms JsProof.Test262.ErrorSequence.Event
#print axioms JsProof.Test262.ErrorSequence.Store
#print axioms JsProof.Test262.ErrorSequence.event
#print axioms JsProof.Test262.ErrorSequence.fail
#print axioms JsProof.Test262.ErrorSequence.thrown
#print axioms JsProof.Test262.ErrorSequence.Labels
#print axioms JsProof.Test262.ErrorSequence.ext
#print axioms JsProof.Test262.ErrorSequence.fn
#print axioms JsProof.Test262.ErrorSequence.plain
#print axioms JsProof.Test262.ErrorSequence.hooks
#print axioms JsProof.Test262.ErrorSequence.aggregate
#print axioms JsProof.Test262.ErrorSequence.realm
#print axioms JsProof.Test262.ErrorSequence.onRead
#print axioms JsProof.Test262.ErrorSequence.trap
#print axioms JsProof.Test262.ErrorSequence.proxy
#print axioms JsProof.Test262.ErrorSequence.access
#print axioms JsProof.Test262.ErrorSequence.exoticArg
#print axioms JsProof.Test262.ErrorSequence.convert
#print axioms JsProof.Test262.ErrorSequence.ops
#print axioms JsProof.Test262.ErrorSequence.finish
#print axioms JsProof.Test262.ErrorSequence.run
#print axioms JsProof.Test262.ErrorSequence.allocate
#print axioms JsProof.Test262.ErrorSequence.array
#print axioms JsProof.Test262.ErrorSequence.before
#print axioms JsProof.Test262.ErrorSequence.agg
#print axioms JsProof.Test262.ErrorSequence.withMessage
#print axioms JsProof.Test262.ErrorSequence.initialized
#print axioms JsProof.Test262.ErrorSequence.beforeCause
#print axioms JsProof.Test262.ErrorSequence.text_first
#print axioms JsProof.Test262.ErrorSequence.stageOne
#print axioms JsProof.Test262.ErrorSequence.stopOne
#print axioms JsProof.Test262.ErrorSequence.stageTwo
#print axioms JsProof.Test262.ErrorSequence.stopTwo
#print axioms JsProof.Test262.ErrorSequence.trapped
#print axioms JsProof.Test262.ErrorSequence.getter
#print axioms JsProof.Test262.ErrorSequence.Preserved
#print axioms JsProof.Test262.ErrorSequence.Exception
#print axioms JsProof.Test262.ErrorSequence.Both
#print axioms JsProof.Test262.ErrorSequence.both
#print axioms JsProof.Test262.ErrorSequence.firstEvent
#print axioms JsProof.Test262.ErrorSequence.msg
#print axioms JsProof.Test262.ErrorSequence.secondEvent
#print axioms JsProof.Test262.ErrorSequence.result
#print axioms JsProof.Test262.ErrorSequence.first_push
#print axioms JsProof.Test262.ErrorSequence.next_push
#print axioms JsProof.Test262.ErrorSequence.InOrder
#print axioms JsProof.Test262.ErrorSequence.ordered
#print axioms JsProof.Test262.ErrorSequence.Pushed
#print axioms JsProof.Test262.ErrorSequence.order_iff
#print axioms JsProof.Test262.ErrorSequence.blank
#print axioms JsProof.Test262.ErrorSequence.initialAgg
#print axioms JsProof.Test262.ErrorSequence.returnedSymbol
#print axioms JsProof.Test262.ErrorSequence.secondSymbol
#print axioms JsProof.Test262.ErrorSequence.rejectedSymbol
#print axioms JsProof.Test262.ErrorSequence.SymbolFailure
#print axioms JsProof.Test262.ErrorSequence.symbol_failure
#print axioms JsProof.Test262.ErrorSequence.dropped
#print axioms JsProof.Test262.ErrorSequence.firstDrop
#print axioms JsProof.Test262.ErrorSequence.secondDrop
#print axioms JsProof.Test262.ErrorSequence.thirdDrop
#print axioms JsProof.Test262.ErrorSequence.ThrowsAt
#print axioms JsProof.Test262.ErrorSequence.throw_at
#print axioms JsProof.Test262.ErrorSequence.HookFailures
#print axioms JsProof.Test262.ErrorSequence.hook_failures
#print axioms JsProof.Test262.ErrorSequence.lex
#print axioms JsProof.Test262.ErrorSequence.Program
#print axioms JsProof.Test262.ErrorSequence.letMessage
#print axioms JsProof.Test262.ErrorSequence.abrupt
#print axioms JsProof.Test262.ErrorSequence.failed
#print axioms JsProof.Test262.ErrorSequence.options
#print axioms JsProof.Test262.ErrorSequence.push
#print axioms JsProof.Test262.ErrorSequence.sequence
#print axioms JsProof.Test262.ErrorSequence.ordinary
#print axioms JsProof.Test262.ErrorSequence.assertTag
#print axioms JsProof.Test262.ErrorSequence.variableName
#print axioms JsProof.Test262.ErrorSequence.method
#print axioms JsProof.Test262.ErrorSequence.exotic
#print axioms JsProof.Test262.ErrorSequence.inactive
#print axioms JsProof.Test262.ErrorSequence.throwsHarness
#print axioms JsProof.Test262.ErrorSequence.throwsText
#print axioms JsProof.Test262.ErrorSequence.symbols
#print axioms JsProof.Test262.ErrorSequence.hooksScript
#print axioms JsProof.Test262.ErrorSequence.parse
#print axioms JsProof.Test262.ErrorSequence.Program.array
#print axioms JsProof.Test262.ErrorSequence.valid
#print axioms JsProof.Test262.ErrorSequence.permitted
#print axioms JsProof.Test262.ErrorSequence.passes
#print axioms JsProof.Test262.ErrorSequence.Runs
#print axioms JsProof.Test262.ErrorSequence.passes_iff
#print axioms JsProof.Test262.ErrorSequence.approved
#print axioms JsProof.Test262.ErrorSequence.Observed
#print axioms JsProof.Test262.ErrorSequence.approved_iff
#print axioms JsProof.Test262.ErrorSequence.Pass
#print axioms JsProof.Test262.ErrorSequence.verified
#print axioms JsProof.Test262.ErrorSequence.Pass.replay
