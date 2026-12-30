import Test262SmFinally
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmFinally.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var f,g,v;f=function*(){try{return 11;}finally{yield 22;}};g=f();v=g.next();assert.sameValue(v.value,22);assert.sameValue(v.done,false);v=g.next();assert.sameValue(v.value,11);assert.sameValue(v.done,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 17;}finally{yield 21;}};var caught=false;g=f();v=g.next();assert.sameValue(v.value,21);assert.sameValue(v.done,false);try{v=g.throw(38);}catch(e){assert.sameValue(e,38);caught=true;}assert.sameValue(caught,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 17;}finally{try{yield 9;}catch(e){}}};g=f();v=g.next();assert.sameValue(v.value,9);assert.sameValue(v.done,false);v=g.throw(38);assert.sameValue(v.value,17);assert.sameValue(v.done,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{yield 9;}finally{do try{return 13;}finally{continue;}while(0);}};g=f();v=g.next();assert.sameValue(v.value,9);assert.sameValue(v.done,false);v=g.return(58);assert.sameValue(v.value,58);assert.sameValue(v.done,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 4;}finally{L:try{return 9;}finally{break L;}}}\ng=f();v=g.next();assert.sameValue(v.value,4);assert.sameValue(v.done,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){do try{return 4;}finally{break;}while(false);return 7;};g=f();v=g.next();assert.sameValue(v.value,7);assert.sameValue(v.done,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 4;}finally{try{try{return 8;}finally{throw 11;}}catch(e){}}};g=f();v=g.next();assert.sameValue(v.value,4);assert.sameValue(v.done,true);" = some true := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 11;}finally{yield 22;}};g=f();v=g.next();assert.sameValue(v.value,22);assert.sameValue(v.done,false);v=g.next();assert.sameValue(v.value,22);assert.sameValue(v.done,true);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 11;}finally{yield 22;}};g=f();v=g.next();assert.sameValue(v.value,22);assert.sameValue(v.done,true);v=g.next();assert.sameValue(v.value,11);assert.sameValue(v.done,true);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 11;}finally{yield 22;}};g=f();v=g.next();assert.sameValue(v.value,22);assert.sameValue(v.done,false);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 17;}finally{yield 21;}};var caught=false;g=f();v=g.next();assert.sameValue(v.value,21);assert.sameValue(v.done,false);try{v=g.throw(39);}catch(e){assert.sameValue(e,38);caught=true;}assert.sameValue(caught,true);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 17;}finally{yield 21;}};var caught=false;g=f();v=g.next();assert.sameValue(v.value,21);assert.sameValue(v.done,false);try{v=g.return(38);}catch(e){assert.sameValue(e,38);caught=true;}assert.sameValue(caught,true);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 17;}finally{yield 21;}};caught=false;g=f();v=g.next();assert.sameValue(v.value,21);assert.sameValue(v.done,false);try{v=g.throw(38);}catch(e){assert.sameValue(e,38);caught=true;}assert.sameValue(caught,true);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{yield 9;}finally{do try{return 13;}finally{break L;}while(0);}};g=f();v=g.next();assert.sameValue(v.value,9);assert.sameValue(v.done,false);v=g.return(58);assert.sameValue(v.value,58);assert.sameValue(v.done,true);" = some false := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 4;}finally{L:try{return 9;}finally{break\nL;}}}\ng=f();v=g.next();assert.sameValue(v.value,4);assert.sameValue(v.done,true);" = none := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 4;}finally{L:try{return 9;}finally{break L;}}} g=f();v=g.next();assert.sameValue(v.value,4);assert.sameValue(v.done,true);" = none := by kernel_rfl
example : inspect "var f,g,v;f=function*(){do try{return 4;}finally{break;}while(true);return 7;};g=f();v=g.next();assert.sameValue(v.value,7);assert.sameValue(v.done,true);" = none := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 4;}finally{try{try{return 8;}finally{throw\n11;}}catch(e){}}};g=f();v=g.next();assert.sameValue(v.value,4);assert.sameValue(v.done,true);" = none := by kernel_rfl
example : inspect "var f,g,v;f=function*(){try{return 4;}finally{try{try{return 8;}finally{throw 11;}}catch(e){}}};g=f();v=g.next();assert.sameValue(v.value,4);assert.sameValue(v.done,true);throw 99;" = none := by kernel_rfl

end JsProof.Test262.SmFinally.Tests

#print axioms JsProof.Test262.SmFinally.Jump
#print axioms JsProof.Test262.SmFinally.Signal
#print axioms JsProof.Test262.SmFinally.Signal.overrideBy
#print axioms JsProof.Test262.SmFinally.Signal.loop
#print axioms JsProof.Test262.SmFinally.Signal.label
#print axioms JsProof.Test262.SmFinally.Signal.caught
#print axioms JsProof.Test262.SmFinally.signal
#print axioms JsProof.Test262.SmFinally.Code
#print axioms JsProof.Test262.SmFinally.Code.valid
#print axioms JsProof.Test262.SmFinally.Op
#print axioms JsProof.Test262.SmFinally.Tail
#print axioms JsProof.Test262.SmFinally.stop
#print axioms JsProof.Test262.SmFinally.compile
#print axioms JsProof.Test262.SmFinally.make
#print axioms JsProof.Test262.SmFinally.host
#print axioms JsProof.Test262.SmFinally.State
#print axioms JsProof.Test262.SmFinally.Answer
#print axioms JsProof.Test262.SmFinally.start
#print axioms JsProof.Test262.SmFinally.resume
#print axioms JsProof.Test262.SmFinally.invoke
#print axioms JsProof.Test262.SmFinally.Invoked
#print axioms JsProof.Test262.SmFinally.invoke_iff
#print axioms JsProof.Test262.SmFinally.deterministic
#print axioms JsProof.Test262.SmFinally.usual
#print axioms JsProof.Test262.SmFinally.frames
#print axioms JsProof.Test262.SmFinally.parked
#print axioms JsProof.Test262.SmFinally.suspend
#print axioms JsProof.Test262.SmFinally.reenter
#print axioms JsProof.Test262.SmFinally.delayed
#print axioms JsProof.Test262.SmFinally.pending_return
#print axioms JsProof.Test262.SmFinally.pending_next
#print axioms JsProof.Test262.SmFinally.pending_throw
#print axioms JsProof.Test262.SmFinally.pending_replaced
#print axioms JsProof.Test262.SmFinally.caught_restores
#print axioms JsProof.Test262.SmFinally.diverted
#print axioms JsProof.Test262.SmFinally.handled
#print axioms JsProof.Test262.SmFinally.nested
#print axioms JsProof.Test262.SmFinally.externally_restored
#print axioms JsProof.Test262.SmFinally.closed
#print axioms JsProof.Test262.SmFinally.Query
#print axioms JsProof.Test262.SmFinally.Query.request
#print axioms JsProof.Test262.SmFinally.Query.method
#print axioms JsProof.Test262.SmFinally.Expect
#print axioms JsProof.Test262.SmFinally.data
#print axioms JsProof.Test262.SmFinally.Seen
#print axioms JsProof.Test262.SmFinally.data_iff
#print axioms JsProof.Test262.SmFinally.Seen.read
#print axioms JsProof.Test262.SmFinally.check
#print axioms JsProof.Test262.SmFinally.Observed
#print axioms JsProof.Test262.SmFinally.check_iff
#print axioms JsProof.Test262.SmFinally.Launch
#print axioms JsProof.Test262.SmFinally.launch
#print axioms JsProof.Test262.SmFinally.allocated
#print axioms JsProof.Test262.SmFinally.Reset
#print axioms JsProof.Test262.SmFinally.Action
#print axioms JsProof.Test262.SmFinally.Program
#print axioms JsProof.Test262.SmFinally.Memory
#print axioms JsProof.Test262.SmFinally.initial
#print axioms JsProof.Test262.SmFinally.Memory.closed
#print axioms JsProof.Test262.SmFinally.ready
#print axioms JsProof.Test262.SmFinally.beginWith
#print axioms JsProof.Test262.SmFinally.stored
#print axioms JsProof.Test262.SmFinally.enabled
#print axioms JsProof.Test262.SmFinally.inherited
#print axioms JsProof.Test262.SmFinally.bound
#print axioms JsProof.Test262.SmFinally.method_read
#print axioms JsProof.Test262.SmFinally.step
#print axioms JsProof.Test262.SmFinally.Checked
#print axioms JsProof.Test262.SmFinally.step_iff
#print axioms JsProof.Test262.SmFinally.abrupt
#print axioms JsProof.Test262.SmFinally.run
#print axioms JsProof.Test262.SmFinally.Steps
#print axioms JsProof.Test262.SmFinally.run_iff
#print axioms JsProof.Test262.SmFinally.checks
#print axioms JsProof.Test262.SmFinally.exact_count
#print axioms JsProof.Test262.SmFinally.approved
#print axioms JsProof.Test262.SmFinally.Runs
#print axioms JsProof.Test262.SmFinally.approved_iff
#print axioms JsProof.Test262.SmFinally.lex
#print axioms JsProof.Test262.SmFinally.Reader
#print axioms JsProof.Test262.SmFinally.literal
#print axioms JsProof.Test262.SmFinally.block
#print axioms JsProof.Test262.SmFinally.single
#print axioms JsProof.Test262.SmFinally.statement
#print axioms JsProof.Test262.SmFinally.reset
#print axioms JsProof.Test262.SmFinally.opening
#print axioms JsProof.Test262.SmFinally.query
#print axioms JsProof.Test262.SmFinally.same
#print axioms JsProof.Test262.SmFinally.endCheck
#print axioms JsProof.Test262.SmFinally.inspection
#print axioms JsProof.Test262.SmFinally.more
#print axioms JsProof.Test262.SmFinally.parse
#print axioms JsProof.Test262.SmFinally.Pass
#print axioms JsProof.Test262.SmFinally.verified
#print axioms JsProof.Test262.SmFinally.Pass.replay
