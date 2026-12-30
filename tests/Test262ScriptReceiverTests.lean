import Test262ScriptReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ScriptReceiver.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect .plain "assert.notSameValue( this, undefined );" = some true := by kernel_rfl
example : inspect .sloppy "function ReturnThis(){return this}if(ReturnThis()!==this){throw new Test262Error('mismatch'+(ReturnThis()));}\nfunction ReturnEvalThis(){return eval('this')}if(ReturnEvalThis()!==this){throw new Test262Error('mismatch'+(ReturnEvalThis()));}" = some true := by kernel_rfl
example : inspect .dynamic "function SetThis(){this.THIS=this}if((new SetThis()).THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+((new SetThis()).THIS.toString()));}\nfunction SetEvalThis(){this.THIS=eval('this')}if((new SetEvalThis()).THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+((new SetEvalThis()).THIS.toString()));}" = some true := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"return this\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}\nMyFunction=new Function(\"return eval('this')\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}" = some true := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"this.THIS=this\");var MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}\nMyFunction=new Function(\"this.THIS=eval('this')\");MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}" = some true := by kernel_rfl
example : inspect .plain "var MyFunction=new Function(\"this.THIS=this\");var MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}\nMyFunction=new Function(\"this.THIS=eval('this')\");MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}" = some false := by kernel_rfl
example : inspect .dynamic "function ReturnThis(){return this}if(ReturnThis()!==this){throw new Test262Error('mismatch'+(ReturnThis()));}\nfunction ReturnEvalThis(){return eval('this')}if(ReturnEvalThis()!==this){throw new Test262Error('mismatch'+(ReturnEvalThis()));}" = some false := by kernel_rfl
example : inspect .sloppy "var MyFunction=new Function(\"return this\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}\nMyFunction=new Function(\"return eval('this')\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}" = some false := by kernel_rfl
example : inspect .sloppy "function ReturnThis(){return\nthis}if(ReturnThis()!==this){throw new Test262Error('mismatch'+(ReturnThis()));}\nfunction ReturnEvalThis(){return eval('this')}if(ReturnEvalThis()!==this){throw new Test262Error('mismatch'+(ReturnEvalThis()));}" = none := by kernel_rfl
example : inspect .dynamic "function SetThis(){this.THIS=this}if((new SetThis()).THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+((new SetThis()).THIS.toString()));}\nfunction SetEvalThis(){this.THIS=eval('other')}if((new SetEvalThis()).THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+((new SetEvalThis()).THIS.toString()));}" = none := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"return this; doOther()\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}\nMyFunction=new Function(\"return eval('this')\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}" = some false := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"this.THIS=this\");var MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}\nMyFunction=new Function(\"this.THIS= (0,eval)('this')\");MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}" = some false := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"'use strict';return this\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}\nMyFunction=new Function(\"return eval('this')\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}" = some false := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"this.THIS=this\");var MyObject=new MyFunction();if(MyObject.THIS.toString()! ==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}\nMyFunction=new Function(\"this.THIS=eval('this')\");MyObject=new MyFunction();if(MyObject.THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+(MyObject.THIS.toString()));}" = none := by kernel_rfl
example : inspect .dynamic "var MyFunction=new Function(\"return this\");if(MyFunction()!==this){throw\nnew Test262Error('mismatch'+(MyFunction()));}\nMyFunction=new Function(\"return eval('this')\");if(MyFunction()!==this){throw new Test262Error('mismatch'+(MyFunction()));}" = none := by kernel_rfl
example : inspect .dynamic "function SetThis(){this.THIS=this}if((new SetThis()).THIS.toString()!==\"[object Array]\"){throw new Test262Error('mismatch'+((new SetThis()).THIS.toString()));}\nfunction SetEvalThis(){this.THIS=eval('this')}if((new SetEvalThis()).THIS.toString()!==\"[object Object]\"){throw new Test262Error('mismatch'+((new SetEvalThis()).THIS.toString()));}" = none := by kernel_rfl
example : inspect .sloppy "function ReturnThis(){return this}if(ReturnThis()!==this){throw new Test262Error('mismatch'+(ReturnThis()));}\nfunction ReturnEvalThis(){return eval('this')}if(ReturnEvalThis()!==this){throw new Test262Error('mismatch'+(ReturnEvalThis()));}other();" = none := by kernel_rfl

end JsProof.Test262.ScriptReceiver.Tests

#print axioms JsProof.Test262.ScriptReceiver.Store
#print axioms JsProof.Test262.ScriptReceiver.global
#print axioms JsProof.Test262.ScriptReceiver.current
#print axioms JsProof.Test262.ScriptReceiver.fnKey
#print axioms JsProof.Test262.ScriptReceiver.evalKey
#print axioms JsProof.Test262.ScriptReceiver.selfKey
#print axioms JsProof.Test262.ScriptReceiver.methodKey
#print axioms JsProof.Test262.ScriptReceiver.method
#print axioms JsProof.Test262.ScriptReceiver.host
#print axioms JsProof.Test262.ScriptReceiver.root
#print axioms JsProof.Test262.ScriptReceiver.initial
#print axioms JsProof.Test262.ScriptReceiver.parseThis
#print axioms JsProof.Test262.ScriptReceiver.engine
#print axioms JsProof.Test262.ScriptReceiver.receiver
#print axioms JsProof.Test262.ScriptReceiver.blocked
#print axioms JsProof.Test262.ScriptReceiver.evaluate
#print axioms JsProof.Test262.ScriptReceiver.Found
#print axioms JsProof.Test262.ScriptReceiver.resolves
#print axioms JsProof.Test262.ScriptReceiver.bare
#print axioms JsProof.Test262.ScriptReceiver.ordinary
#print axioms JsProof.Test262.ScriptReceiver.strict_hidden
#print axioms JsProof.Test262.ScriptReceiver.assignThis
#print axioms JsProof.Test262.ScriptReceiver.fresh
#print axioms JsProof.Test262.ScriptReceiver.born
#print axioms JsProof.Test262.ScriptReceiver.withSelf
#print axioms JsProof.Test262.ScriptReceiver.Constructed
#print axioms JsProof.Test262.ScriptReceiver.built
#print axioms JsProof.Test262.ScriptReceiver.tagOps
#print axioms JsProof.Test262.ScriptReceiver.tag
#print axioms JsProof.Test262.ScriptReceiver.Seen
#print axioms JsProof.Test262.ScriptReceiver.seen
#print axioms JsProof.Test262.ScriptReceiver.firstName
#print axioms JsProof.Test262.ScriptReceiver.lastName
#print axioms JsProof.Test262.ScriptReceiver.declare
#print axioms JsProof.Test262.ScriptReceiver.left
#print axioms JsProof.Test262.ScriptReceiver.partialHost
#print axioms JsProof.Test262.ScriptReceiver.named
#print axioms JsProof.Test262.ScriptReceiver.Declared
#print axioms JsProof.Test262.ScriptReceiver.declared
#print axioms JsProof.Test262.ScriptReceiver.CallGlobal
#print axioms JsProof.Test262.ScriptReceiver.call_global
#print axioms JsProof.Test262.ScriptReceiver.returned
#print axioms JsProof.Test262.ScriptReceiver.both_calls
#print axioms JsProof.Test262.ScriptReceiver.firstInstance
#print axioms JsProof.Test262.ScriptReceiver.lastInstance
#print axioms JsProof.Test262.ScriptReceiver.BothNew
#print axioms JsProof.Test262.ScriptReceiver.constructors
#print axioms JsProof.Test262.ScriptReceiver.dynamicKey
#print axioms JsProof.Test262.ScriptReceiver.objectKey
#print axioms JsProof.Test262.ScriptReceiver.myFn
#print axioms JsProof.Test262.ScriptReceiver.both
#print axioms JsProof.Test262.ScriptReceiver.fnDeclared
#print axioms JsProof.Test262.ScriptReceiver.pairDeclared
#print axioms JsProof.Test262.ScriptReceiver.compiled
#print axioms JsProof.Test262.ScriptReceiver.expose
#print axioms JsProof.Test262.ScriptReceiver.publish
#print axioms JsProof.Test262.ScriptReceiver.dynamicAllocation
#print axioms JsProof.Test262.ScriptReceiver.fnFirst
#print axioms JsProof.Test262.ScriptReceiver.fnNext
#print axioms JsProof.Test262.ScriptReceiver.CompiledCalls
#print axioms JsProof.Test262.ScriptReceiver.compiled_calls
#print axioms JsProof.Test262.ScriptReceiver.fnA
#print axioms JsProof.Test262.ScriptReceiver.instanceA
#print axioms JsProof.Test262.ScriptReceiver.mid
#print axioms JsProof.Test262.ScriptReceiver.afterA
#print axioms JsProof.Test262.ScriptReceiver.fnB
#print axioms JsProof.Test262.ScriptReceiver.instanceB
#print axioms JsProof.Test262.ScriptReceiver.afterB
#print axioms JsProof.Test262.ScriptReceiver.CompiledNew
#print axioms JsProof.Test262.ScriptReceiver.compiled_new
#print axioms JsProof.Test262.ScriptReceiver.lex
#print axioms JsProof.Test262.ScriptReceiver.Program
#print axioms JsProof.Test262.ScriptReceiver.readReceiver
#print axioms JsProof.Test262.ScriptReceiver.body
#print axioms JsProof.Test262.ScriptReceiver.readTop
#print axioms JsProof.Test262.ScriptReceiver.methodTokens
#print axioms JsProof.Test262.ScriptReceiver.invoke
#print axioms JsProof.Test262.ScriptReceiver.validation
#print axioms JsProof.Test262.ScriptReceiver.ordinaryOne
#print axioms JsProof.Test262.ScriptReceiver.declarations
#print axioms JsProof.Test262.ScriptReceiver.dynamicOne
#print axioms JsProof.Test262.ScriptReceiver.dynamicPair
#print axioms JsProof.Test262.ScriptReceiver.parse
#print axioms JsProof.Test262.ScriptReceiver.identity
#print axioms JsProof.Test262.ScriptReceiver.interior
#print axioms JsProof.Test262.ScriptReceiver.Compiled
#print axioms JsProof.Test262.ScriptReceiver.compiled_iff
#print axioms JsProof.Test262.ScriptReceiver.Mode
#print axioms JsProof.Test262.ScriptReceiver.Mode.allowed
#print axioms JsProof.Test262.ScriptReceiver.approved
#print axioms JsProof.Test262.ScriptReceiver.Top
#print axioms JsProof.Test262.ScriptReceiver.script_this
#print axioms JsProof.Test262.ScriptReceiver.Result
#print axioms JsProof.Test262.ScriptReceiver.compiled_result
#print axioms JsProof.Test262.ScriptReceiver.rejects
#print axioms JsProof.Test262.ScriptReceiver.approved_iff
#print axioms JsProof.Test262.ScriptReceiver.Pass
#print axioms JsProof.Test262.ScriptReceiver.verified
#print axioms JsProof.Test262.ScriptReceiver.Pass.replay
