import Test262SmBreak
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmBreak.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},12);" = some true := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,0);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},12);" = some false := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},15);" = some false := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()\n=>{for(const i of wrapThrow()){break;}},12);" = none := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw\n12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},12);" = none := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled\n++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},12);" = none := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:false};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){continue;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},12);" = none := by kernel_rfl
example : inspect "var returnCalled=0;function* wrapNoThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:7,done:true};},return(){returnCalled++;return {};}};for(const i of iter){yield i;}}for(const i of wrapNoThrow()){break;}assert.sameValue(returnCalled,1);function* wrapThrow(){let iter={[Symbol.iterator](){return this;},next(){return {value:8,done:false};},return(){throw 12;}};for(const i of iter){yield i;}}assertThrowsValue(()=>{for(const i of wrapThrow()){break;}},12);" = none := by kernel_rfl

end JsProof.Test262.SmBreak.Tests

#print axioms JsProof.Test262.SmBreak.Pending
#print axioms JsProof.Test262.SmBreak.Log
#print axioms JsProof.Test262.SmBreak.number
#print axioms JsProof.Test262.SmBreak.iterator
#print axioms JsProof.Test262.SmBreak.result
#print axioms JsProof.Test262.SmBreak.world
#print axioms JsProof.Test262.SmBreak.note
#print axioms JsProof.Test262.SmBreak.inner
#print axioms JsProof.Test262.SmBreak.beginLoop
#print axioms JsProof.Test262.SmBreak.outer
#print axioms JsProof.Test262.SmBreak.suspended
#print axioms JsProof.Test262.SmBreak.exited
#print axioms JsProof.Test262.SmBreak.nested_yield
#print axioms JsProof.Test262.SmBreak.nested_break
#print axioms JsProof.Test262.SmBreak.nested_throw
#print axioms JsProof.Test262.SmBreak.previous_throw
#print axioms JsProof.Test262.SmBreak.Program
#print axioms JsProof.Test262.SmBreak.approved
#print axioms JsProof.Test262.SmBreak.Runs
#print axioms JsProof.Test262.SmBreak.approved_iff
#print axioms JsProof.Test262.SmBreak.lex
#print axioms JsProof.Test262.SmBreak.generator
#print axioms JsProof.Test262.SmBreak.loop
#print axioms JsProof.Test262.SmBreak.parse
#print axioms JsProof.Test262.SmBreak.Pass
#print axioms JsProof.Test262.SmBreak.verified
#print axioms JsProof.Test262.SmBreak.Pass.replay
