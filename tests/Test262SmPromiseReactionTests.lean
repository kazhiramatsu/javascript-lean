import Test262SmPromiseReaction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmPromiseReaction.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "var promise=Promise.resolve(16);var FakeCtor=function(exec){exec(function(){},function(){});};Object.defineProperty(Promise,Symbol.species,{value:FakeCtor});promise.then(function(){});" = some true := by kernel_rfl
example : inspect true "var promise=Promise.resolve(16);var FakeCtor=function(exec){exec(function(){},function(){});};Object.defineProperty(Promise,Symbol.species,{value:FakeCtor});promise.then(function(){});" = some true := by kernel_rfl
example : inspect true "var promise=Promise.resolve(16);var FakeCtor=function(exec){exec(function(){},function(){});};Object.defineProperty(Promise,Symbol.species,{value:FakeCtor});promise.then(function(){throw 9;});" = some false := by kernel_rfl
example : inspect false "var promise=Promise.resolve(16);var FakeCtor=function(exec){exec(function(){});};Object.defineProperty(Promise,Symbol.species,{value:FakeCtor});promise.then(function(){});" = none := by kernel_rfl
example : inspect true "Promise.all.call(class { constructor(exec){exec(()=>{},()=>{});} static resolve(){return /* sync */ {then(){}};} },[null]);" = some true := by kernel_rfl
example : inspect true "Promise.all.call(class { constructor(exec){exec(()\n=>{},()=>{});} static resolve(){return /* sync */ {then(){}};} },[null]);" = none := by kernel_rfl
example : inspect false "Promise.all.call(class { constructor(exec){exec(()=>{},()=>{});} static resolve(){return\n/* sync */ {then(){}};} },[null]);" = none := by kernel_rfl
example : inspect true "Promise.all.call(class { constructor(exec){exec(()=>{},()=>{});} static resolve(){return /* sync */ {then(f){f();}};} },[null]);" = none := by kernel_rfl
example : inspect false "var global=$262.createRealm().global;Promise.prototype.then=global.Promise.prototype.then;var p1=new Promise(function f(r){r(19);});var p2=p1.then(function g(){});" = some true := by kernel_rfl
example : inspect false "var global=$262.createRealm().global;Promise.prototype.then=global.Promise.prototype.then;var p1=new Promise(function f(r){r(19);});var p2=p1.then(function g(){throw 17;});" = some false := by kernel_rfl
example : inspect true "var global=$262.createRealm().global;Promise.prototype.then=Promise.prototype.then;var p1=new Promise(function f(r){r(19);});var p2=p1.then(function g(){});" = none := by kernel_rfl
example : inspect true "var emptyIterator={next(){return { done:true };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'number');return function(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.allSettled(8);Promise.race(7);" = some true := by kernel_rfl
example : inspect false "var emptyIterator={next(){return { done:true };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'number');return function(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.allSettled(8);Promise.race(7);" = some false := by kernel_rfl
example : inspect true "var emptyIterator={next(){return { done:true };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'object');return function(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.allSettled(8);Promise.race(7);" = some false := by kernel_rfl
example : inspect true "var emptyIterator={next(){return { done:true };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'number');return\nfunction(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.allSettled(8);Promise.race(7);" = none := by kernel_rfl
example : inspect true "var emptyIterator={next(){return { done:false };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'number');return function(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.allSettled(8);Promise.race(7);" = none := by kernel_rfl
example : inspect true "var emptyIterator={next(){return { done:true };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'number');return function(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.race(8);Promise.race(7);" = none := by kernel_rfl
example : inspect true "var emptyIterator={next(){return { done:true };}};Object.defineProperty(Number.prototype,Symbol.iterator,{configurable:true,get(){assert.sameValue(typeof this,'number');return function(){ assert.sameValue(typeof this,'number');return emptyIterator;} }});Promise.all(9);Promise.allSettled(8);Promise.race(7);;void 0;" = none := by kernel_rfl

end JsProof.Test262.SmPromiseReaction.Tests

#print axioms JsProof.Test262.SmPromiseReaction.Route
#print axioms JsProof.Test262.SmPromiseReaction.initial
#print axioms JsProof.Test262.SmPromiseReaction.first
#print axioms JsProof.Test262.SmPromiseReaction.fakePrototype
#print axioms JsProof.Test262.SmPromiseReaction.fake
#print axioms JsProof.Test262.SmPromiseReaction.fakeBody
#print axioms JsProof.Test262.SmPromiseReaction.prepared
#print axioms JsProof.Test262.SmPromiseReaction.speciesFields
#print axioms JsProof.Test262.SmPromiseReaction.switched
#print axioms JsProof.Test262.SmPromiseReaction.customRealm
#print axioms JsProof.Test262.SmPromiseReaction.CustomProperties
#print axioms JsProof.Test262.SmPromiseReaction.custom_properties
#print axioms JsProof.Test262.SmPromiseReaction.remoteFunction
#print axioms JsProof.Test262.SmPromiseReaction.remoteCtor
#print axioms JsProof.Test262.SmPromiseReaction.remotePrototype
#print axioms JsProof.Test262.SmPromiseReaction.remoteThen
#print axioms JsProof.Test262.SmPromiseReaction.pair
#print axioms JsProof.Test262.SmPromiseReaction.borrowedPrototype
#print axioms JsProof.Test262.SmPromiseReaction.replaced
#print axioms JsProof.Test262.SmPromiseReaction.second
#print axioms JsProof.Test262.SmPromiseReaction.ForeignProperties
#print axioms JsProof.Test262.SmPromiseReaction.foreign_properties
#print axioms JsProof.Test262.SmPromiseReaction.Route.realm
#print axioms JsProof.Test262.SmPromiseReaction.Route.source
#print axioms JsProof.Test262.SmPromiseReaction.Route.method
#print axioms JsProof.Test262.SmPromiseReaction.Route.fallback
#print axioms JsProof.Test262.SmPromiseReaction.Route.actual
#print axioms JsProof.Test262.SmPromiseReaction.select
#print axioms JsProof.Test262.SmPromiseReaction.Selection
#print axioms JsProof.Test262.SmPromiseReaction.selection
#print axioms JsProof.Test262.SmPromiseReaction.default_only
#print axioms JsProof.Test262.SmPromiseReaction.Route.inherited
#print axioms JsProof.Test262.SmPromiseReaction.Route.result
#print axioms JsProof.Test262.SmPromiseReaction.Receiver
#print axioms JsProof.Test262.SmPromiseReaction.receiver
#print axioms JsProof.Test262.SmPromiseReaction.Provider
#print axioms JsProof.Test262.SmPromiseReaction.Provider.role
#print axioms JsProof.Test262.SmPromiseReaction.Provider.layout
#print axioms JsProof.Test262.SmPromiseReaction.Pair
#print axioms JsProof.Test262.SmPromiseReaction.functions
#print axioms JsProof.Test262.SmPromiseReaction.executor
#print axioms JsProof.Test262.SmPromiseReaction.issue
#print axioms JsProof.Test262.SmPromiseReaction.Captured
#print axioms JsProof.Test262.SmPromiseReaction.capture
#print axioms JsProof.Test262.SmPromiseReaction.Route.provider
#print axioms JsProof.Test262.SmPromiseReaction.Route.handlers
#print axioms JsProof.Test262.SmPromiseReaction.Reaction
#print axioms JsProof.Test262.SmPromiseReaction.State
#print axioms JsProof.Test262.SmPromiseReaction.OutcomeOf
#print axioms JsProof.Test262.SmPromiseReaction.sourceState
#print axioms JsProof.Test262.SmPromiseReaction.source_resolved
#print axioms JsProof.Test262.SmPromiseReaction.reserve
#print axioms JsProof.Test262.SmPromiseReaction.prepare
#print axioms JsProof.Test262.SmPromiseReaction.attach
#print axioms JsProof.Test262.SmPromiseReaction.attach_after
#print axioms JsProof.Test262.SmPromiseReaction.queued
#print axioms JsProof.Test262.SmPromiseReaction.deferred
#print axioms JsProof.Test262.SmPromiseReaction.Handler
#print axioms JsProof.Test262.SmPromiseReaction.handlerResult
#print axioms JsProof.Test262.SmPromiseReaction.completion
#print axioms JsProof.Test262.SmPromiseReaction.channel
#print axioms JsProof.Test262.SmPromiseReaction.Receipt
#print axioms JsProof.Test262.SmPromiseReaction.discharge
#print axioms JsProof.Test262.SmPromiseReaction.step
#print axioms JsProof.Test262.SmPromiseReaction.external_head
#print axioms JsProof.Test262.SmPromiseReaction.native_head
#print axioms JsProof.Test262.SmPromiseReaction.endState
#print axioms JsProof.Test262.SmPromiseReaction.receipt
#print axioms JsProof.Test262.SmPromiseReaction.delivered
#print axioms JsProof.Test262.SmPromiseReaction.custom_ignored
#print axioms JsProof.Test262.SmPromiseReaction.borrowed_local
#print axioms JsProof.Test262.SmPromiseReaction.Success
#print axioms JsProof.Test262.SmPromiseReaction.success_iff
#print axioms JsProof.Test262.SmPromiseReaction.All.iterator
#print axioms JsProof.Test262.SmPromiseReaction.All.arrayPrototype
#print axioms JsProof.Test262.SmPromiseReaction.All.callMethod
#print axioms JsProof.Test262.SmPromiseReaction.All.valuesMethod
#print axioms JsProof.Test262.SmPromiseReaction.All.prototype
#print axioms JsProof.Test262.SmPromiseReaction.All.constructorId
#print axioms JsProof.Test262.SmPromiseReaction.All.resolveMethod
#print axioms JsProof.Test262.SmPromiseReaction.All.input
#print axioms JsProof.Test262.SmPromiseReaction.All.ready
#print axioms JsProof.Test262.SmPromiseReaction.All.array
#print axioms JsProof.Test262.SmPromiseReaction.All.instancePair
#print axioms JsProof.Test262.SmPromiseReaction.All.outer
#print axioms JsProof.Test262.SmPromiseReaction.All.Invoked
#print axioms JsProof.Test262.SmPromiseReaction.All.invoked
#print axioms JsProof.Test262.SmPromiseReaction.All.layout
#print axioms JsProof.Test262.SmPromiseReaction.All.cursor
#print axioms JsProof.Test262.SmPromiseReaction.All.item
#print axioms JsProof.Test262.SmPromiseReaction.All.FirstValue
#print axioms JsProof.Test262.SmPromiseReaction.All.first_value
#print axioms JsProof.Test262.SmPromiseReaction.All.Next
#print axioms JsProof.Test262.SmPromiseReaction.All.resolve
#print axioms JsProof.Test262.SmPromiseReaction.All.next
#print axioms JsProof.Test262.SmPromiseReaction.All.resumed
#print axioms JsProof.Test262.SmPromiseReaction.All.exhausted
#print axioms JsProof.Test262.SmPromiseReaction.All.Count
#print axioms JsProof.Test262.SmPromiseReaction.All.Count.offer
#print axioms JsProof.Test262.SmPromiseReaction.All.Count.finish
#print axioms JsProof.Test262.SmPromiseReaction.All.ignored_then
#print axioms JsProof.Test262.SmPromiseReaction.All.Call
#print axioms JsProof.Test262.SmPromiseReaction.All.Finished
#print axioms JsProof.Test262.SmPromiseReaction.All.finish
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Event
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Store
#print axioms JsProof.Test262.SmPromiseReaction.GetV.emptyIterator
#print axioms JsProof.Test262.SmPromiseReaction.GetV.nextMethod
#print axioms JsProof.Test262.SmPromiseReaction.GetV.getter
#print axioms JsProof.Test262.SmPromiseReaction.GetV.numberPrototype
#print axioms JsProof.Test262.SmPromiseReaction.GetV.base
#print axioms JsProof.Test262.SmPromiseReaction.GetV.fields
#print axioms JsProof.Test262.SmPromiseReaction.GetV.numberObject
#print axioms JsProof.Test262.SmPromiseReaction.GetV.iteratorObject
#print axioms JsProof.Test262.SmPromiseReaction.GetV.ready
#print axioms JsProof.Test262.SmPromiseReaction.GetV.defined
#print axioms JsProof.Test262.SmPromiseReaction.GetV.realm
#print axioms JsProof.Test262.SmPromiseReaction.GetV.save
#print axioms JsProof.Test262.SmPromiseReaction.GetV.methodBody
#print axioms JsProof.Test262.SmPromiseReaction.GetV.enter
#print axioms JsProof.Test262.SmPromiseReaction.GetV.calls
#print axioms JsProof.Test262.SmPromiseReaction.GetV.live
#print axioms JsProof.Test262.SmPromiseReaction.GetV.ops
#print axioms JsProof.Test262.SmPromiseReaction.GetV.box
#print axioms JsProof.Test262.SmPromiseReaction.GetV.afterGet
#print axioms JsProof.Test262.SmPromiseReaction.GetV.afterCall
#print axioms JsProof.Test262.SmPromiseReaction.GetV.yielded
#print axioms JsProof.Test262.SmPromiseReaction.GetV.pull
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Visit
#print axioms JsProof.Test262.SmPromiseReaction.GetV.visit
#print axioms JsProof.Test262.SmPromiseReaction.GetV.untouched
#print axioms JsProof.Test262.SmPromiseReaction.GetV.visited
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Method
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Method.name
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Method.id
#print axioms JsProof.Test262.SmPromiseReaction.GetV.promiseObject
#print axioms JsProof.Test262.SmPromiseReaction.GetV.resultArray
#print axioms JsProof.Test262.SmPromiseReaction.GetV.promised
#print axioms JsProof.Test262.SmPromiseReaction.GetV.done
#print axioms JsProof.Test262.SmPromiseReaction.GetV.items
#print axioms JsProof.Test262.SmPromiseReaction.GetV.stop
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Ready
#print axioms JsProof.Test262.SmPromiseReaction.GetV.initial_ready
#print axioms JsProof.Test262.SmPromiseReaction.GetV.retained
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Ready.next
#print axioms JsProof.Test262.SmPromiseReaction.GetV.payload
#print axioms JsProof.Test262.SmPromiseReaction.GetV.after
#print axioms JsProof.Test262.SmPromiseReaction.GetV.result
#print axioms JsProof.Test262.SmPromiseReaction.GetV.outcome
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Settled
#print axioms JsProof.Test262.SmPromiseReaction.GetV.settling
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Trip
#print axioms JsProof.Test262.SmPromiseReaction.GetV.trip
#print axioms JsProof.Test262.SmPromiseReaction.GetV.h1
#print axioms JsProof.Test262.SmPromiseReaction.GetV.h2
#print axioms JsProof.Test262.SmPromiseReaction.GetV.s1
#print axioms JsProof.Test262.SmPromiseReaction.GetV.s2
#print axioms JsProof.Test262.SmPromiseReaction.GetV.s3
#print axioms JsProof.Test262.SmPromiseReaction.GetV.Sequence
#print axioms JsProof.Test262.SmPromiseReaction.GetV.sequence
#print axioms JsProof.Test262.SmPromiseReaction.Route.setup
#print axioms JsProof.Test262.SmPromiseReaction.Route.completion
#print axioms JsProof.Test262.SmPromiseReaction.Route.shape
#print axioms JsProof.Test262.SmPromiseReaction.shape
#print axioms JsProof.Test262.SmPromiseReaction.Program
#print axioms JsProof.Test262.SmPromiseReaction.approved
#print axioms JsProof.Test262.SmPromiseReaction.Runs
#print axioms JsProof.Test262.SmPromiseReaction.approved_iff
#print axioms JsProof.Test262.SmPromiseReaction.lex
#print axioms JsProof.Test262.SmPromiseReaction.callback
#print axioms JsProof.Test262.SmPromiseReaction.customTokens
#print axioms JsProof.Test262.SmPromiseReaction.foreignTokens
#print axioms JsProof.Test262.SmPromiseReaction.all
#print axioms JsProof.Test262.SmPromiseReaction.typeCheck
#print axioms JsProof.Test262.SmPromiseReaction.combine
#print axioms JsProof.Test262.SmPromiseReaction.getV
#print axioms JsProof.Test262.SmPromiseReaction.parse
#print axioms JsProof.Test262.SmPromiseReaction.Pass
#print axioms JsProof.Test262.SmPromiseReaction.checked
#print axioms JsProof.Test262.SmPromiseReaction.verified
#print axioms JsProof.Test262.SmPromiseReaction.onlyStrict
#print axioms JsProof.Test262.SmPromiseReaction.checked_getV
#print axioms JsProof.Test262.SmPromiseReaction.strict_only
#print axioms JsProof.Test262.SmPromiseReaction.Pass.replay
