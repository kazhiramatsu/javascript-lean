import Test262SmDelegate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmDelegate.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function results(results){var i=0;function next(){return results[i++];}var iter={next:next};var ret={};ret[Symbol.iterator]=function(){return iter;};return ret;}function* yield_results(expected){return yield* results(expected);}function collect_results(iterable){var ret=[];var result;var iter=iterable[Symbol.iterator]();do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:6},{value:7,done:false},{value:8,done:true}];assert.deepEqual(expected,collect_results(results(expected)));assert.deepEqual(expected,collect_results(yield_results(expected)));" = some true := by kernel_rfl
example : inspect "function results(results){var i=0;function next(){return results[i++];}var iter={next:next};var ret={};ret[Symbol.iterator]=function(){return iter;};return ret;}function* yield_results(expected,n){return yield* n?yield_results(expected,n-1):results(expected);}function collect_results(iterable){var ret=[];var result;var iter=iterable[Symbol.iterator]();do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:6},{value:7,done:false},{value:8,done:true}];assert.deepEqual(expected,collect_results(results(expected)));assert.deepEqual(expected,collect_results(yield_results(expected,6)));" = some true := by kernel_rfl
example : inspect "function results(results){var i=0;function iterator(){return this;}function next(){return results[i++];}var ret={next:next};ret[Symbol.iterator]=iterator;return ret;}function* yield_results(expected){return yield* new Proxy(results(expected),{});}function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:6},{value:7,done:false},{value:8,done:true}];assert.deepEqual(expected,collect_results(results(expected)));assert.deepEqual(expected,collect_results(yield_results(expected)));" = some true := by kernel_rfl
example : inspect "function* countdown(n){while(n>0){yield n;yield* countdown(--n);}return 9;}function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:2,done:false},{value:1,done:false},{value:1,done:false},{value:9,done:true},];assert.deepEqual(expected,collect_results(countdown(2)));" = some true := by kernel_rfl
example : inspect "function* countdown(n){while(n>0){yield (yield* countdown(--n));}return 9;}function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:9,done:false},{value:9,done:false},{value:9,done:false},{value:9,done:true},];assert.deepEqual(collect_results(countdown(2)),expected);" = some true := by kernel_rfl
example : inspect "function Iter(){function next(){if(arguments.length!=1)throw Error;return {value:7,done:true}}this.next=next;this[Symbol.iterator]=function(){return this;};}function* delegate(iter){return yield* iter;}var iter=delegate(new Iter());assert.deepEqual(iter.next(),{value:7,done:true});" = some true := by kernel_rfl
example : inspect "var log=\"\";function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}function Iter(val,count){function next(){log+=\"n\";return {get done(){log+=\"d\";return count--==0;},get value(){log+=\"v\";return val;}}}function iterator(){log+=\"i\";return this;}this.next=next;this[Symbol.iterator]=iterator;}function* delegate(iter){return yield* iter;}var inner=new Iter(3,1);var outer=delegate(inner);outer.next();outer.next();assert.sameValue(log,\"indndv\");assert.deepEqual(outer.next(),{value:undefined,done:true});assert.sameValue(log,\"indndv\");" = some true := by kernel_rfl
example : inspect "function results(results){var i=0;function next(){return results[i++];}var iter={next:next};var ret={};ret[Symbol.iterator]=function(){return iter;};return ret;}function* yield_results(expected){return yield* results(expected);}function collect_results(iterable){var ret=[];var result;var iter=iterable[Symbol.iterator]();do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:6},{value:7,done:true},{value:8,done:true}];assert.deepEqual(expected,collect_results(results(expected)));assert.deepEqual(expected,collect_results(yield_results(expected)));" = some false := by kernel_rfl
example : inspect "function results(results){var i=0;function next(){return results[i\n++];}var iter={next:next};var ret={};ret[Symbol.iterator]=function(){return iter;};return ret;}function* yield_results(expected){return yield* results(expected);}function collect_results(iterable){var ret=[];var result;var iter=iterable[Symbol.iterator]();do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:6},{value:7,done:false},{value:8,done:true}];assert.deepEqual(expected,collect_results(results(expected)));assert.deepEqual(expected,collect_results(yield_results(expected)));" = none := by kernel_rfl
example : inspect "function results(results){var i=0;function iterator(){return this;}function next(){return results[i++];}var ret={next:next};ret[Symbol.iterator]=iterator;return iter;}function* yield_results(expected){return yield* new Proxy(results(expected),{});}function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:6},{value:7,done:false},{value:8,done:true}];assert.deepEqual(expected,collect_results(results(expected)));assert.deepEqual(expected,collect_results(yield_results(expected)));" = none := by kernel_rfl
example : inspect "function* countdown(n){while(n>0){yield (yield/*\n*/* countdown(--n));}return 9;}function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:9,done:false},{value:9,done:false},{value:9,done:false},{value:9,done:true},];assert.deepEqual(collect_results(countdown(2)),expected);" = none := by kernel_rfl
example : inspect "function* countdown(n){while(n>0){yield n;yield* countdown(--n);}return 9;}function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}var expected=[{value:3,done:false},{value:1,done:false},{value:1,done:false},{value:9,done:true},];assert.deepEqual(expected,collect_results(countdown(2)));" = some false := by kernel_rfl
example : inspect "function Iter(){function next(){if(arguments.length!=0)throw Error;return {value:7,done:true}}this.next=next;this[Symbol.iterator]=function(){return this;};}function* delegate(iter){return yield* iter;}var iter=delegate(new Iter());assert.deepEqual(iter.next(),{value:7,done:true});" = some false := by kernel_rfl
example : inspect "function Iter(){function next(){if(arguments.length!==1)throw Error;return {value:7,done:true}}this.next=next;this[Symbol.iterator]=function(){return this;};}function* delegate(iter){return yield* iter;}var iter=delegate(new Iter());assert.deepEqual(iter.next(),{value:7,done:true});" = none := by kernel_rfl
example : inspect "var log=\"\";function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}function Iter(val,count){function next(){log+=\"n\";return {get done(){log+=\"d\";return count\n--==0;},get value(){log+=\"v\";return val;}}}function iterator(){log+=\"i\";return this;}this.next=next;this[Symbol.iterator]=iterator;}function* delegate(iter){return yield* iter;}var inner=new Iter(3,1);var outer=delegate(inner);outer.next();outer.next();assert.sameValue(log,\"indndv\");assert.deepEqual(outer.next(),{value:undefined,done:true});assert.sameValue(log,\"indndv\");" = none := by kernel_rfl
example : inspect "var log=\"\";function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}function Iter(val,count){function next(){log+=\"n\";return {get done(){log+=\"d\";return count--==0;},get value(){log+=\"v\";return val;}}}function iterator(){log+=\"i\";return this;}this.next=next;this[Symbol.iterator]=iterator;}function* delegate(iter){return yield* iter;}var inner=new Iter(3,1);var outer=delegate(inner);outer.next();outer.next();assert.sameValue(log,\"indvndv\");assert.deepEqual(outer.next(),{value:undefined,done:true});assert.sameValue(log,\"indndv\");" = some false := by kernel_rfl
example : inspect "var log=\"\";function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}function Iter(val,count){function next(){log+=\"n\";return {get done(){log+=\"d\";return count--==0;},get value(){log+=\"v\";return val;}}}function iterator(){log+=\"i\";return this;}this.next=next;this[Symbol.iterator]=iterator;}function* delegate(iter){return yield* iter;}var inner=new Iter(3,1);var outer=delegate(inner);outer.next();assert.sameValue(log,\"indndv\");assert.deepEqual(outer.next(),{value:undefined,done:true});assert.sameValue(log,\"indndv\");" = some false := by kernel_rfl
example : inspect "var log=\"\";function collect_results(iter){var ret=[];var result;do{result=iter.next();ret.push(result);}while(!result.done);return ret;}function Iter(val,count){function next(){log+=\"n\";return {get done(){log+=\"d\";return count--==0;},get value(){log+=\"v\";return val;}}}function iterator(){log+=\"i\";return this;}this.next=next;this[Symbol.iterator]=iterator;}function* delegate(iter){return yield* iter;}var inner=new Iter(3,1);var outer=delegate(inner);outer.next();outer.next();assert.sameValue(log,\"indndv\");assert.deepEqual(outer.next(),{value:0,done:true});assert.sameValue(log,\"indndv\");" = some false := by kernel_rfl
example : inspect "function Iter(){function next(){if(arguments.length!=1)throw Error;return {value:7,done:true}}this.next=next;this[Symbol.iterator]=function(){return this;}}function* delegate(iter){return yield* iter;}var iter=delegate(new Iter());assert.deepEqual(iter.next(),{value:7,done:true});" = some true := by kernel_rfl
example : inspect "function Iter(){function next(){if(arguments.length!=1)throw Error;return {value:7,done:true}}this.next=next;this[Symbol.iterator]=function(){return this;} junk}function* delegate(iter){return yield* iter;}var iter=delegate(new Iter());assert.deepEqual(iter.next(),{value:7,done:true});" = none := by kernel_rfl
example : inspect "function Iter(){function next(){if(arguments.length!=1)throw Error;return {value:7,done:true}}this.next=next;this[Symbol.iterator]=function(){return this;}function* delegate(iter){return yield* iter;}var iter=delegate(new Iter());assert.deepEqual(iter.next(),{value:7,done:true});" = none := by kernel_rfl

end JsProof.Test262.SmDelegate.Tests

#print axioms JsProof.Test262.SmDelegate.Shape
#print axioms JsProof.Test262.SmDelegate.Shape.finished
#print axioms JsProof.Test262.SmDelegate.Shape.data
#print axioms JsProof.Test262.SmDelegate.Shape.bit
#print axioms JsProof.Test262.SmDelegate.Route
#print axioms JsProof.Test262.SmDelegate.Route.iterator
#print axioms JsProof.Test262.SmDelegate.Route.record
#print axioms JsProof.Test262.SmDelegate.Route.start
#print axioms JsProof.Test262.SmDelegate.supply
#print axioms JsProof.Test262.SmDelegate.acquired
#print axioms JsProof.Test262.SmDelegate.queried
#print axioms JsProof.Test262.SmDelegate.receipt
#print axioms JsProof.Test262.SmDelegate.supplied
#print axioms JsProof.Test262.SmDelegate.forwarded
#print axioms JsProof.Test262.SmDelegate.finished
#print axioms JsProof.Test262.SmDelegate.complete
#print axioms JsProof.Test262.SmDelegate.Collect
#print axioms JsProof.Test262.SmDelegate.stopped
#print axioms JsProof.Test262.SmDelegate.Collect.exact
#print axioms JsProof.Test262.SmDelegate.Through
#print axioms JsProof.Test262.SmDelegate.chained
#print axioms JsProof.Test262.SmDelegate.Through.exact
#print axioms JsProof.Test262.SmDelegate.terminal
#print axioms JsProof.Test262.SmDelegate.produced
#print axioms JsProof.Test262.SmDelegate.stream
#print axioms JsProof.Test262.SmDelegate.stream_finishes
#print axioms JsProof.Test262.SmDelegate.Style
#print axioms JsProof.Test262.SmDelegate.combine
#print axioms JsProof.Test262.SmDelegate.countdown
#print axioms JsProof.Test262.SmDelegate.Iterations
#print axioms JsProof.Test262.SmDelegate.countdown_iff
#print axioms JsProof.Test262.SmDelegate.marks
#print axioms JsProof.Test262.SmDelegate.turns
#print axioms JsProof.Test262.SmDelegate.logFor
#print axioms JsProof.Test262.SmDelegate.Counted
#print axioms JsProof.Test262.SmDelegate.counted_iff
#print axioms JsProof.Test262.SmDelegate.suffix_log
#print axioms JsProof.Test262.SmDelegate.getter_log
#print axioms JsProof.Test262.SmDelegate.onEntry
#print axioms JsProof.Test262.SmDelegate.arity
#print axioms JsProof.Test262.SmDelegate.initial_request
#print axioms JsProof.Test262.SmDelegate.exhausted
#print axioms JsProof.Test262.SmDelegate.no_additional_get
#print axioms JsProof.Test262.SmDelegate.Deep
#print axioms JsProof.Test262.SmDelegate.deep_iff
#print axioms JsProof.Test262.SmDelegate.direct
#print axioms JsProof.Test262.SmDelegate.wrapped
#print axioms JsProof.Test262.SmDelegate.collected
#print axioms JsProof.Test262.SmDelegate.Program
#print axioms JsProof.Test262.SmDelegate.approved
#print axioms JsProof.Test262.SmDelegate.Runs
#print axioms JsProof.Test262.SmDelegate.approved_iff
#print axioms JsProof.Test262.SmDelegate.Read
#print axioms JsProof.Test262.SmDelegate.scan
#print axioms JsProof.Test262.SmDelegate.lex
#print axioms JsProof.Test262.SmDelegate.need
#print axioms JsProof.Test262.SmDelegate.record
#print axioms JsProof.Test262.SmDelegate.records
#print axioms JsProof.Test262.SmDelegate.expectedList
#print axioms JsProof.Test262.SmDelegate.collect
#print axioms JsProof.Test262.SmDelegate.delegate
#print axioms JsProof.Test262.SmDelegate.deep
#print axioms JsProof.Test262.SmDelegate.eqCheck
#print axioms JsProof.Test262.SmDelegate.endCheck
#print axioms JsProof.Test262.SmDelegate.factory
#print axioms JsProof.Test262.SmDelegate.parseChain
#print axioms JsProof.Test262.SmDelegate.parseLoop
#print axioms JsProof.Test262.SmDelegate.setNext
#print axioms JsProof.Test262.SmDelegate.parseArgs
#print axioms JsProof.Test262.SmDelegate.logCheck
#print axioms JsProof.Test262.SmDelegate.pulls
#print axioms JsProof.Test262.SmDelegate.parseGetter
#print axioms JsProof.Test262.SmDelegate.parse
#print axioms JsProof.Test262.SmDelegate.Pass
#print axioms JsProof.Test262.SmDelegate.verified
#print axioms JsProof.Test262.SmDelegate.Pass.replay
