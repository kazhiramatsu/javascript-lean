import Test262SmClassCatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassCatch.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return;}}}assert.throws(ReferenceError,()=>new derived());" = some true := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{return;}catch(e){try{return null;}catch(e){}}}}assert.throws(ReferenceError,()=>new derived());" = some true := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return\n}}}assert.throws(ReferenceError,()=>new derived);" = some true := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return null;}}}assert.throws(TypeError,()=>new derived());" = some true := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{return null;}catch(e){return;}}}assert.throws(TypeError,()=>new derived());" = some true := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{return null;}catch(e){return;}}}assert.throws(ReferenceError,()=>new derived());" = some false := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return null;}}}assert.throws(ReferenceError,()=>new derived());" = some false := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{return;}catch(e){try{return null;}catch(e){}}}}assert.throws(TypeError,()=>new derived());" = some false := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){eval();}());}catch(e){return;}}}assert.throws(ReferenceError,()=>new derived());" = none := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval('1'));}());}catch(e){return;}}}assert.throws(ReferenceError,()=>new derived());" = none := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return\nnull;}}}assert.throws(ReferenceError,()=>new derived());" = none := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return;}}}assert.throws(ReferenceError,()\n=>new derived());" = none := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{super();(function(){p1(eval());}());}catch(e){return;}}}assert.throws(ReferenceError,()=>new derived());" = none := by kernel_rfl
example : inspect "class base{}class derived extends base{constructor(){try{(function(){p1(eval());}());}catch(e){return;}}}assert.throws(ReferenceError,()=>new derived());0;" = none := by kernel_rfl

end JsProof.Test262.SmClassCatch.Tests

#print axioms JsProof.Test262.SmClassCatch.lex
#print axioms JsProof.Test262.SmClassCatch.scheme
#print axioms JsProof.Test262.SmClassCatch.piece
#print axioms JsProof.Test262.SmClassCatch.End
#print axioms JsProof.Test262.SmClassCatch.First
#print axioms JsProof.Test262.SmClassCatch.Recovery
#print axioms JsProof.Test262.SmClassCatch.Program
#print axioms JsProof.Test262.SmClassCatch.early
#print axioms JsProof.Test262.SmClassCatch.first
#print axioms JsProof.Test262.SmClassCatch.catchHead
#print axioms JsProof.Test262.SmClassCatch.handler
#print axioms JsProof.Test262.SmClassCatch.parse
#print axioms JsProof.Test262.SmClassCatch.absent
#print axioms JsProof.Test262.SmClassCatch.unresolved
#print axioms JsProof.Test262.SmClassCatch.invoke
#print axioms JsProof.Test262.SmClassCatch.skipped
#print axioms JsProof.Test262.SmClassCatch.End.value
#print axioms JsProof.Test262.SmClassCatch.leave
#print axioms JsProof.Test262.SmClassCatch.protectedBody
#print axioms JsProof.Test262.SmClassCatch.nested
#print axioms JsProof.Test262.SmClassCatch.bypass
#print axioms JsProof.Test262.SmClassCatch.rescue
#print axioms JsProof.Test262.SmClassCatch.returned
#print axioms JsProof.Test262.SmClassCatch.Program.exit
#print axioms JsProof.Test262.SmClassCatch.Program.afterTry
#print axioms JsProof.Test262.SmClassCatch.body
#print axioms JsProof.Test262.SmClassCatch.ready
#print axioms JsProof.Test262.SmClassCatch.hidden_error
#print axioms JsProof.Test262.SmClassCatch.setup
#print axioms JsProof.Test262.SmClassCatch.derived
#print axioms JsProof.Test262.SmClassCatch.End.error
#print axioms JsProof.Test262.SmClassCatch.answer
#print axioms JsProof.Test262.SmClassCatch.late
#print axioms JsProof.Test262.SmClassCatch.approved
#print axioms JsProof.Test262.SmClassCatch.Runs
#print axioms JsProof.Test262.SmClassCatch.approved_iff
#print axioms JsProof.Test262.SmClassCatch.Runs.distinct
#print axioms JsProof.Test262.SmClassCatch.Pass
#print axioms JsProof.Test262.SmClassCatch.verified
#print axioms JsProof.Test262.SmClassCatch.Pass.replay
