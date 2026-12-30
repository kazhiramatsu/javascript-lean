import Test262ClassCaptureArgs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ClassCaptureArgs.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : identity .regular ≠ identity .generator := fresh (by decide)
example : writes .getter = [(.body,identity .getter)] := by kernel_rfl
example : writes .setter = [(.formal,identity .setter),(.body,identity .setter)] := by kernel_rfl
example (q : Queue) : (asyncEnd q).unhandled = q.unhandled := (synchronous q).2.2.2.2
example : inspect "var fn, fnParam;var gen, genParam;var asyncFn, asyncFnParam;class C{static{(function({test262=fnParam=arguments}){fn=arguments;})('first');(function*({test262=genParam=arguments}){gen=arguments;})('second').next();(async function({test262=asyncFnParam=arguments}){asyncFn=arguments;})('third');}}assert.compareArray(['first'],fn,'body');assert.compareArray(['first'],fnParam,'parameter');assert.compareArray(['second'],gen,'body');assert.compareArray(['second'],genParam,'parameter');assert.compareArray(['third'],asyncFn,'body');assert.compareArray(['third'],asyncFnParam,'parameter');" = some true := by kernel_rfl
example : inspect "var instance;var method, methodParam;var getter;var setter, setterParam;var genMethod, genMethodParam;var asyncMethod, asyncMethodParam;class C{static{instance=new class{method({test262=methodParam=arguments}){method=arguments;}get accessor(){getter=arguments;}set accessor({test262=setterParam=arguments}){setter=arguments;}*gen({test262=genMethodParam=arguments}){genMethod=arguments;}async async({test262=asyncMethodParam=arguments}){asyncMethod=arguments;}}();}}instance.method('red');instance.accessor;instance.accessor='blue';instance.gen('green').next();instance.async('gold');assert.compareArray(['red'],method,'body');assert.compareArray(['red'],methodParam,'parameter');assert.compareArray([],getter,'body');assert.compareArray(['blue'],setter,'body');assert.compareArray(['blue'],setterParam,'parameter');assert.compareArray(['green'],genMethod,'body');assert.compareArray(['green'],genMethodParam,'parameter');assert.compareArray(['gold'],asyncMethod,'body');assert.compareArray(['gold'],asyncMethodParam,'parameter');" = some true := by kernel_rfl
example : inspect "var fn, fnParam;var gen, genParam;var asyncFn, asyncFnParam;class C{static{(function({test262=fnParam=arguments}){fn=arguments;})('first');(function*({test262=genParam=arguments}){gen=arguments;})('second');(async function({test262=asyncFnParam=arguments}){asyncFn=arguments;})('third');}}assert.compareArray(['first'],fn,'body');assert.compareArray(['first'],fnParam,'parameter');assert.compareArray(['second'],gen,'body');assert.compareArray(['second'],genParam,'parameter');assert.compareArray(['third'],asyncFn,'body');assert.compareArray(['third'],asyncFnParam,'parameter');" = none := by kernel_rfl
example : inspect "var fn, fnParam;var gen, genParam;var asyncFn, asyncFnParam;class C{static{(function({test262=fnParam=arguments}){fn=arguments;})('first');(function*({test262=genParam=arguments}){gen=arguments;})('second').next();(async\nfunction({test262=asyncFnParam=arguments}){asyncFn=arguments;})('third');}}assert.compareArray(['first'],fn,'body');assert.compareArray(['first'],fnParam,'parameter');assert.compareArray(['second'],gen,'body');assert.compareArray(['second'],genParam,'parameter');assert.compareArray(['third'],asyncFn,'body');assert.compareArray(['third'],asyncFnParam,'parameter');" = none := by kernel_rfl
example : inspect "var fn, fnParam;var gen, genParam;var asyncFn, asyncFnParam;class C{static{(function({length=fnParam=arguments}){fn=arguments;})('first');(function*({test262=genParam=arguments}){gen=arguments;})('second').next();(async function({test262=asyncFnParam=arguments}){asyncFn=arguments;})('third');}}assert.compareArray(['first'],fn,'body');assert.compareArray(['first'],fnParam,'parameter');assert.compareArray(['second'],gen,'body');assert.compareArray(['second'],genParam,'parameter');assert.compareArray(['third'],asyncFn,'body');assert.compareArray(['third'],asyncFnParam,'parameter');" = none := by kernel_rfl
example : inspect "var instance;var method, methodParam;var getter;var setter, setterParam;var genMethod, genMethodParam;var asyncMethod, asyncMethodParam;class C{static{instance=new class{method({test262=methodParam=arguments}){method=arguments;}get accessor(){getter=arguments;}set accessor({test262=setterParam=arguments}){setter=arguments;}*gen({test262=genMethodParam=arguments}){genMethod=arguments;}async async({test262=asyncMethodParam=arguments}){asyncMethod=arguments;}}();}}instance.method('red');instance.accessor;instance.accessor='blue';instance.gen('green').next();instance.async('gold');assert.compareArray(['red'],method,'body');assert.compareArray(['red'],methodParam,'parameter');assert.compareArray([],getter,'body');assert.compareArray(['blue'],setter,'body');assert.compareArray(['green'],setterParam,'parameter');assert.compareArray(['green'],genMethod,'body');assert.compareArray(['green'],genMethodParam,'parameter');assert.compareArray(['gold'],asyncMethod,'body');assert.compareArray(['gold'],asyncMethodParam,'parameter');" = some false := by kernel_rfl
example : inspect "var instance;var method, methodParam;var getter;var setter, setterParam;var genMethod, genMethodParam;var asyncMethod, asyncMethodParam;class C{static{instance=new class{method({test262=methodParam=arguments}){method=arguments;}get accessor(){getter=arguments;}set accessor({test262=setterParam=arguments}){setter=arguments;}*gen({test262=genMethodParam=arguments}){genMethod=arguments;}async async({test262=asyncMethodParam=arguments}){asyncMethod=arguments;}}();}}instance.method('red');instance.accessor;instance.accessor='blue';instance.gen('green').next();instance.async('gold');assert.compareArray(['red'],method,'body');assert.compareArray(['red'],methodParam,'parameter');assert.compareArray(['red'],getter,'body');assert.compareArray(['blue'],setter,'body');assert.compareArray(['blue'],setterParam,'parameter');assert.compareArray(['green'],genMethod,'body');assert.compareArray(['green'],genMethodParam,'parameter');assert.compareArray(['gold'],asyncMethod,'body');assert.compareArray(['gold'],asyncMethodParam,'parameter');" = some false := by kernel_rfl
example : inspect "var instance;var method, methodParam;var getter;var setter, setterParam;var genMethod, genMethodParam;var asyncMethod, asyncMethodParam;class C{static{instance=new class{method({test262=methodParam=arguments}){method=arguments;}get accessor(){getter=arguments;}set accessor({test262=setterParam=arguments}){setter=arguments;}*gen({test262=genMethodParam=arguments}){genMethod=arguments;}async async({test262=asyncMethodParam=arguments}){asyncMethod=arguments;}}();}}instance.method('red');instance.accessor;instance.accessor='blue';instance.method('green').next();instance.async('gold');assert.compareArray(['red'],method,'body');assert.compareArray(['red'],methodParam,'parameter');assert.compareArray([],getter,'body');assert.compareArray(['blue'],setter,'body');assert.compareArray(['blue'],setterParam,'parameter');assert.compareArray(['green'],genMethod,'body');assert.compareArray(['green'],genMethodParam,'parameter');assert.compareArray(['gold'],asyncMethod,'body');assert.compareArray(['gold'],asyncMethodParam,'parameter');" = none := by kernel_rfl
example : inspect "var instance;var method, methodParam;var getter;var setter, setterParam;var genMethod, genMethodParam;var asyncMethod, asyncMethodParam;class C{static{instance=new class{method({test262=methodParam=arguments}){method=arguments;}get accessor(){getter=arguments;}set accessor({test262=setterParam=arguments}){setter=arguments;}*gen({test262=genMethodParam=arguments}){genMethod=arguments;}async\nasync({test262=asyncMethodParam=arguments}){asyncMethod=arguments;}}();}}instance.method('red');instance.accessor;instance.accessor='blue';instance.gen('green').next();instance.async('gold');assert.compareArray(['red'],method,'body');assert.compareArray(['red'],methodParam,'parameter');assert.compareArray([],getter,'body');assert.compareArray(['blue'],setter,'body');assert.compareArray(['blue'],setterParam,'parameter');assert.compareArray(['green'],genMethod,'body');assert.compareArray(['green'],genMethodParam,'parameter');assert.compareArray(['gold'],asyncMethod,'body');assert.compareArray(['gold'],asyncMethodParam,'parameter');" = none := by kernel_rfl
example : inspect "var instance;var method, methodParam;var getter;var setter, setterParam;var genMethod, genMethodParam;var asyncMethod, asyncMethodParam;class C{static{instance=new class{method({test262=setterParam=arguments}){method=arguments;}get accessor(){getter=arguments;}set accessor({test262=setterParam=arguments}){setter=arguments;}*gen({test262=genMethodParam=arguments}){genMethod=arguments;}async async({test262=asyncMethodParam=arguments}){asyncMethod=arguments;}}();}}instance.method('red');instance.accessor;instance.accessor='blue';instance.gen('green').next();instance.async('gold');assert.compareArray(['red'],method,'body');assert.compareArray(['red'],methodParam,'parameter');assert.compareArray([],getter,'body');assert.compareArray(['blue'],setter,'body');assert.compareArray(['blue'],setterParam,'parameter');assert.compareArray(['green'],genMethod,'body');assert.compareArray(['green'],genMethodParam,'parameter');assert.compareArray(['gold'],asyncMethod,'body');assert.compareArray(['gold'],asyncMethodParam,'parameter');" = none := by kernel_rfl

end JsProof.Test262.ClassCaptureArgs.Tests

#print axioms JsProof.Test262.ClassCaptureArgs.OwnRead
#print axioms JsProof.Test262.ClassCaptureArgs.actual_length
#print axioms JsProof.Test262.ClassCaptureArgs.actual_descriptor
#print axioms JsProof.Test262.ClassCaptureArgs.actual_index
#print axioms JsProof.Test262.ClassCaptureArgs.args
#print axioms JsProof.Test262.ClassCaptureArgs.literal
#print axioms JsProof.Test262.ClassCaptureArgs.first
#print axioms JsProof.Test262.ClassCaptureArgs.literal_layout
#print axioms JsProof.Test262.ClassCaptureArgs.comparison
#print axioms JsProof.Test262.ClassCaptureArgs.compare_iff
#print axioms JsProof.Test262.ClassCaptureArgs.prototypeChain
#print axioms JsProof.Test262.ClassCaptureArgs.Defaulted
#print axioms JsProof.Test262.ClassCaptureArgs.defaulted
#print axioms JsProof.Test262.ClassCaptureArgs.Role
#print axioms JsProof.Test262.ClassCaptureArgs.arity
#print axioms JsProof.Test262.ClassCaptureArgs.Identity
#print axioms JsProof.Test262.ClassCaptureArgs.identity
#print axioms JsProof.Test262.ClassCaptureArgs.fresh
#print axioms JsProof.Test262.ClassCaptureArgs.Position
#print axioms JsProof.Test262.ClassCaptureArgs.History
#print axioms JsProof.Test262.ClassCaptureArgs.prepare
#print axioms JsProof.Test262.ClassCaptureArgs.store
#print axioms JsProof.Test262.ClassCaptureArgs.writes
#print axioms JsProof.Test262.ClassCaptureArgs.same_actuals
#print axioms JsProof.Test262.ClassCaptureArgs.Iterator
#print axioms JsProof.Test262.ClassCaptureArgs.suspended
#print axioms JsProof.Test262.ClassCaptureArgs.running
#print axioms JsProof.Test262.ClassCaptureArgs.finished
#print axioms JsProof.Test262.ClassCaptureArgs.generator
#print axioms JsProof.Test262.ClassCaptureArgs.resume
#print axioms JsProof.Test262.ClassCaptureArgs.Queue
#print axioms JsProof.Test262.ClassCaptureArgs.okResult
#print axioms JsProof.Test262.ClassCaptureArgs.asyncBegin
#print axioms JsProof.Test262.ClassCaptureArgs.asyncEnd
#print axioms JsProof.Test262.ClassCaptureArgs.asyncFinish
#print axioms JsProof.Test262.ClassCaptureArgs.synchronous
#print axioms JsProof.Test262.ClassCaptureArgs.Delivered
#print axioms JsProof.Test262.ClassCaptureArgs.delivered
#print axioms JsProof.Test262.ClassCaptureArgs.matched
#print axioms JsProof.Test262.ClassCaptureArgs.captured
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.first
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.slot
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.readPart
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.writePart
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.getter
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.pair
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.prototype
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.merged
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.Call
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.Log
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.Store
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.invoke
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.initial
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.blankBody
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.instanceHeap
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.constructed
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.name
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.fn
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.receiver
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.push
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.Dispatch
#print axioms JsProof.Test262.ClassCaptureArgs.Methods.dispatched
#print axioms JsProof.Test262.ClassCaptureArgs.required
#print axioms JsProof.Test262.ClassCaptureArgs.Invocation
#print axioms JsProof.Test262.ClassCaptureArgs.allowed
#print axioms JsProof.Test262.ClassCaptureArgs.Checked
#print axioms JsProof.Test262.ClassCaptureArgs.checked
#print axioms JsProof.Test262.ClassCaptureArgs.lex
#print axioms JsProof.Test262.ClassCaptureArgs.Program
#print axioms JsProof.Test262.ClassCaptureArgs.localName
#print axioms JsProof.Test262.ClassCaptureArgs.globalNames
#print axioms JsProof.Test262.ClassCaptureArgs.parameters
#print axioms JsProof.Test262.ClassCaptureArgs.signature
#print axioms JsProof.Test262.ClassCaptureArgs.actual
#print axioms JsProof.Test262.ClassCaptureArgs.Supplied
#print axioms JsProof.Test262.ClassCaptureArgs.invocations
#print axioms JsProof.Test262.ClassCaptureArgs.members
#print axioms JsProof.Test262.ClassCaptureArgs.comparisonRead
#print axioms JsProof.Test262.ClassCaptureArgs.assertions
#print axioms JsProof.Test262.ClassCaptureArgs.parse
#print axioms JsProof.Test262.ClassCaptureArgs.append
#print axioms JsProof.Test262.ClassCaptureArgs.dispatch
#print axioms JsProof.Test262.ClassCaptureArgs.completed
#print axioms JsProof.Test262.ClassCaptureArgs.Invoked
#print axioms JsProof.Test262.ClassCaptureArgs.regularOnly
#print axioms JsProof.Test262.ClassCaptureArgs.executed
#print axioms JsProof.Test262.ClassCaptureArgs.Invoked.all
#print axioms JsProof.Test262.ClassCaptureArgs.exact_count
#print axioms JsProof.Test262.ClassCaptureArgs.distinct
#print axioms JsProof.Test262.ClassCaptureArgs.approved
#print axioms JsProof.Test262.ClassCaptureArgs.Effects
#print axioms JsProof.Test262.ClassCaptureArgs.approved_iff
#print axioms JsProof.Test262.ClassCaptureArgs.Pass
#print axioms JsProof.Test262.ClassCaptureArgs.verified
#print axioms JsProof.Test262.ClassCaptureArgs.Pass.replay
