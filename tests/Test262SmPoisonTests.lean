import Test262SmPoison
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmPoison.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.next=function(){return {get done(){throw Poison},value:2}};inner.throw=log_calls(inner.throw);assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");inner=g(0);outer=delegate(inner);inner.next=function(){return {done:true,get value(){throw Poison}}};inner.throw=log_calls(inner.throw);assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = some true := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = some true := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.next=function(){return {get done(){throw Poison},value:2}};inner.throw=log_calls(inner.throw);assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");inner=g(0);outer=delegate(inner);inner.next=function(){return {done:false,get value(){throw Poison}}};inner.throw=log_calls(inner.throw);assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.next=function(){return {get done(){throw Poison},value:2}};inner.throw=log_calls(inner.throw);assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"x\");inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");inner=g(0);outer=delegate(inner);inner.next=function(){return {done:true,get value(){throw Poison}}};inner.throw=log_calls(inner.throw);assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = some false := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw\nPoison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(inner),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\") assertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\";return method.call(this);};}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\");assertThrowsValue(outer.next.bind(outer),Error);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\"\nreturn method.call(this);}}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\")\nassertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = some true := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\"\nreturn method.call(this);}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\")\nassertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\"\nreturn method.call(this);} extra}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\")\nassertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl
example : inspect "function* g(n){for(var i=0;i<n;i++)yield i;}function* delegate(iter){return yield* iter;}var log=\"\",inner,outer;var Poison=new Error;function log_calls(method){return function(){log+=\"x\" return method.call(this);}}function poison(receiver,prop){Object.defineProperty(receiver,prop,{get:function(){throw Poison}});}inner=g(0);outer=delegate(inner);inner.throw=log_calls(inner.throw);poison(inner,\"next\")\nassertThrowsValue(outer.next.bind(outer),Poison);assert.sameValue(log,\"\");" = none := by kernel_rfl

end JsProof.Test262.SmPoison.Tests

#print axioms JsProof.Test262.SmPoison.Poison
#print axioms JsProof.Test262.SmPoison.hook
#print axioms JsProof.Test262.SmPoison.thrown
#print axioms JsProof.Test262.SmPoison.trail
#print axioms JsProof.Test262.SmPoison.receipt
#print axioms JsProof.Test262.SmPoison.failed
#print axioms JsProof.Test262.SmPoison.unchanged
#print axioms JsProof.Test262.SmPoison.would_log
#print axioms JsProof.Test262.SmPoison.Probe
#print axioms JsProof.Test262.SmPoison.Program
#print axioms JsProof.Test262.SmPoison.approved
#print axioms JsProof.Test262.SmPoison.Performed
#print axioms JsProof.Test262.SmPoison.Runs
#print axioms JsProof.Test262.SmPoison.approved_iff
#print axioms JsProof.Test262.SmPoison.lex
#print axioms JsProof.Test262.SmPoison.setup
#print axioms JsProof.Test262.SmPoison.replaceNext
#print axioms JsProof.Test262.SmPoison.probe
#print axioms JsProof.Test262.SmPoison.follow
#print axioms JsProof.Test262.SmPoison.parse
#print axioms JsProof.Test262.SmPoison.Pass
#print axioms JsProof.Test262.SmPoison.verified
#print axioms JsProof.Test262.SmPoison.Pass.replay
