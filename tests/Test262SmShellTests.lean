import Test262SmShell
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmShell.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var inner=g(2);var outer1=delegate(inner);var outer2=delegate(inner);assertIteratorNext(outer2,0);assertIteratorNext(inner,1);assertIteratorDone(outer1,undefined);assertIteratorDone(outer2,undefined);" = some true := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var inner=g(2);var outer1=delegate(inner);var outer2=delegate(inner);assertIteratorNext(outer2,0);assertIteratorNext(inner,0);assertIteratorDone(outer1,undefined);assertIteratorDone(outer2,undefined);" = some false := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var inner=g(2);var outer1=delegate(inner);var outer2=delegate(inner);assertIteratorNext(outer3,0);assertIteratorNext(inner,1);assertIteratorDone(outer1,undefined);assertIteratorDone(outer2,undefined);" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i\n++)yield i;}function* delegate(iter){return yield* iter;}var inner=g(2);var outer1=delegate(inner);var outer2=delegate(inner);assertIteratorNext(outer2,0);assertIteratorNext(inner,1);assertIteratorDone(outer1,undefined);assertIteratorDone(outer2,undefined);" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g).prototype;var GeneratorObjectPrototype_next=GeneratorObjectPrototype.next;var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;inner.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,outer.next().patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);innerNextFn=function(){return {value:4,done:true};};assertIteratorDone(outer,4);var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;GeneratorObjectPrototype.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,GeneratorObjectPrototype_next.call(outer).patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);" = some true := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g).prototype;var GeneratorObjectPrototype_next=GeneratorObjectPrototype.next;var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;inner.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,outer.next().patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,2);innerNextFn=function(){return {value:4,done:true};};assertIteratorDone(outer,4);var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;GeneratorObjectPrototype.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,GeneratorObjectPrototype_next.call(outer).patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);" = some false := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g).prototype;var GeneratorObjectPrototype_next=GeneratorObjectPrototype.next;var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;inner.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,outer.next().patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);innerNextFn=function(){return {value:4,done:true};};assertIteratorDone(outer,5);var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;GeneratorObjectPrototype.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,GeneratorObjectPrototype_next.call(outer).patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);" = some false := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var GeneratorObjectPrototype=Object.getPrototypeOf(g).prototype;var GeneratorObjectPrototype_next=GeneratorObjectPrototype.next;var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;inner.next=function(){return innerNextFn.call(inner);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,outer.next().patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);innerNextFn=function(){return {value:4,done:true};};assertIteratorDone(outer,4);var inner=g(4);var outer=delegate(inner);var innerNextFn=GeneratorObjectPrototype_next;GeneratorObjectPrototype.next=function(){return innerNextFn.call(this);};assertIteratorNext(outer,0);innerNextFn=function(){return {patched:true};};assert.sameValue(true,GeneratorObjectPrototype_next.call(outer).patched);innerNextFn=GeneratorObjectPrototype_next;assertIteratorNext(outer,1);" = none := by kernel_rfl
example : inspect "var log=\"\";function IteratorWrapper(iterator){return {next:function(val){log+=\"n\";return iterator.next(val);},throw:function(exn){log+=\"t\";return iterator.throw(exn);}};}function IterableWrapper(iterable){var ret={};ret[Symbol.iterator]=function(){log+=\"i\";return IteratorWrapper(iterable[Symbol.iterator]());}\nreturn ret;}function* delegate(iter){return yield* iter;}var iter=delegate(IterableWrapper([3]));assertIteratorNext(iter,3);assertIteratorDone(iter,undefined);assert.sameValue(log,\"inn\");iter=delegate([4,2]);assertIteratorNext(iter,4);assert.sameValue(log,\"inn\");" = some true := by kernel_rfl
example : inspect "var log=\"\";function IteratorWrapper(iterator){return {next:function(val){log+=\"n\";return iterator.next(val);},throw:function(exn){log+=\"t\";return iterator.throw(exn);}};}function IterableWrapper(iterable){var ret={};ret[Symbol.iterator]=function(){log+=\"i\";return IteratorWrapper(iterable[Symbol.iterator]());}\nreturn ret;}function* delegate(iter){return yield* iter;}var iter=delegate(IterableWrapper([3]));assertIteratorNext(iter,3);assertIteratorDone(iter,undefined);assert.sameValue(log,\"innn\");iter=delegate([4,2]);assertIteratorNext(iter,4);assert.sameValue(log,\"inn\");" = some false := by kernel_rfl
example : inspect "var log=\"\";function IteratorWrapper(iterator){return {next:function(val){log+=\"n\";return iterator.next(val);},throw:function(exn){log+=\"t\";return iterator.throw(exn);}};}function IterableWrapper(iterable){var ret={};ret[Symbol.iterator]=function(){log+=\"i\";return IteratorWrapper(iterable[Symbol.iterator]());} return ret;}function* delegate(iter){return yield* iter;}var iter=delegate(IterableWrapper([3]));assertIteratorNext(iter,3);assertIteratorDone(iter,undefined);assert.sameValue(log,\"inn\");iter=delegate([4,2]);assertIteratorNext(iter,4);assert.sameValue(log,\"inn\");" = none := by kernel_rfl
example : inspect "var log=\"\";function IteratorWrapper(iterator){return {next:function(val){log+=\"n\";return iterator.next();},throw:function(exn){log+=\"t\";return iterator.throw(exn);}};}function IterableWrapper(iterable){var ret={};ret[Symbol.iterator]=function(){log+=\"i\";return IteratorWrapper(iterable[Symbol.iterator]());}\nreturn ret;}function* delegate(iter){return yield* iter;}var iter=delegate(IterableWrapper([3]));assertIteratorNext(iter,3);assertIteratorDone(iter,undefined);assert.sameValue(log,\"inn\");iter=delegate([4,2]);assertIteratorNext(iter,4);assert.sameValue(log,\"inn\");" = none := by kernel_rfl

end JsProof.Test262.SmShell.Tests

#print axioms JsProof.Test262.SmShell.Source
#print axioms JsProof.Test262.SmShell.Entry
#print axioms JsProof.Test262.SmShell.Method
#print axioms JsProof.Test262.SmShell.Target
#print axioms JsProof.Test262.SmShell.Cursor
#print axioms JsProof.Test262.SmShell.Frame
#print axioms JsProof.Test262.SmShell.ResultCell
#print axioms JsProof.Test262.SmShell.Instruction
#print axioms JsProof.Test262.SmShell.Program
#print axioms JsProof.Test262.SmShell.indexed
#print axioms JsProof.Test262.SmShell.Source.slot
#print axioms JsProof.Test262.SmShell.Source.route
#print axioms JsProof.Test262.SmShell.Source.observable
#print axioms JsProof.Test262.SmShell.Cursor.first
#print axioms JsProof.Test262.SmShell.Cursor.redirect
#print axioms JsProof.Test262.SmShell.delegateCall
#print axioms JsProof.Test262.SmShell.visible
#print axioms JsProof.Test262.SmShell.invoke
#print axioms JsProof.Test262.SmShell.ordinary_next
#print axioms JsProof.Test262.SmShell.saved_binding
#print axioms JsProof.Test262.SmShell.changes
#print axioms JsProof.Test262.SmShell.record
#print axioms JsProof.Test262.SmShell.closeOrRelay
#print axioms JsProof.Test262.SmShell.request
#print axioms JsProof.Test262.SmShell.Requested
#print axioms JsProof.Test262.SmShell.request_iff
#print axioms JsProof.Test262.SmShell.update
#print axioms JsProof.Test262.SmShell.access
#print axioms JsProof.Test262.SmShell.patched_forwarded
#print axioms JsProof.Test262.SmShell.wrapper_events
#print axioms JsProof.Test262.SmShell.installed
#print axioms JsProof.Test262.SmShell.Accessed
#print axioms JsProof.Test262.SmShell.updated_iff
#print axioms JsProof.Test262.SmShell.access_iff
#print axioms JsProof.Test262.SmShell.fresh
#print axioms JsProof.Test262.SmShell.step
#print axioms JsProof.Test262.SmShell.Did
#print axioms JsProof.Test262.SmShell.step_iff
#print axioms JsProof.Test262.SmShell.run
#print axioms JsProof.Test262.SmShell.Ran
#print axioms JsProof.Test262.SmShell.run_iff
#print axioms JsProof.Test262.SmShell.initial
#print axioms JsProof.Test262.SmShell.Runs
#print axioms JsProof.Test262.SmShell.approved
#print axioms JsProof.Test262.SmShell.approved_iff
#print axioms JsProof.Test262.SmShell.Read
#print axioms JsProof.Test262.SmShell.lex
#print axioms JsProof.Test262.SmShell.counter
#print axioms JsProof.Test262.SmShell.inner
#print axioms JsProof.Test262.SmShell.outer
#print axioms JsProof.Test262.SmShell.argument
#print axioms JsProof.Test262.SmShell.helper
#print axioms JsProof.Test262.SmShell.sequence
#print axioms JsProof.Test262.SmShell.lookupShared
#print axioms JsProof.Test262.SmShell.shared
#print axioms JsProof.Test262.SmShell.replacement
#print axioms JsProof.Test262.SmShell.flag
#print axioms JsProof.Test262.SmShell.command
#print axioms JsProof.Test262.SmShell.region
#print axioms JsProof.Test262.SmShell.patch
#print axioms JsProof.Test262.SmShell.wrapper
#print axioms JsProof.Test262.SmShell.values
#print axioms JsProof.Test262.SmShell.arrayChecks
#print axioms JsProof.Test262.SmShell.arrays
#print axioms JsProof.Test262.SmShell.parse
#print axioms JsProof.Test262.SmShell.Pass
#print axioms JsProof.Test262.SmShell.verified
#print axioms JsProof.Test262.SmShell.Pass.replay
