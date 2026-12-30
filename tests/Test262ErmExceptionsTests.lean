import Test262ErmExceptions
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmExceptions.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨[],⟨[8],1,6⟩,⟨[2],1,4⟩,⟨2,[4]⟩,5,
  ⟨[4],[5],3,3,.first,.second⟩,⟨[6],[7],2,3,.first,.second⟩⟩ = true := by kernel_rfl
example : (pair .stack ⟨[9],[8],4,4,.first,.second⟩ ErmSync.realm).isSome = true := by kernel_rfl
example : (pair .prior ⟨[9],[8],4,4,.second,.first⟩ ErmSync.realm).isSome = false := by kernel_rfl

example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = some true := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,userCodeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = some false := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,firstDisposeError,\"prior\");}}RunTestTwo();" = some false := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return\n12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl
example : inspect "function TestEarly(){{throw\nnew Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw userCodeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw unknown;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(wrong){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl
example : inspect "function TestEarly(){{throw new Test262Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.suppressed,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl
example : inspect "function TestEarly(){{throw new Error(\"source\");using x={value:6,[Symbol.dispose](){return 12;}};}};assert.throws(Test262Error,()=>TestEarly(),\"monitor\");function TestLate(){{using x={value:6,[Symbol.dispose](){return 12;}};throw new Test262Error(\"source\");}};assert.throws(Test262Error,()=>TestLate(),\"monitor\");function TestFresh(){{using x={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");function TestScalar(){using x=9;};assert.throws(TypeError,()=>TestScalar(),\"monitor\");let userCodeError=new Test262Error(\"first failure\");let disposeError=new Test262Error(\"second failure\");function TestPrior(){{using x={value:6,[Symbol.dispose](){throw disposeError;}};throw userCodeError;}};assert.throws(SuppressedError,()=>TestPrior(),\"monitor\");function RunTestPrior(){try{TestPrior();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,disposeError,\"now\");assert.sameValue(error.suppressed,userCodeError,\"prior\");}}RunTestPrior();let firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{using x={value:6,[Symbol.dispose](){throw firstDisposeError;}};using y={value:6,[Symbol.dispose](){throw secondDisposeError;}};}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = none := by kernel_rfl

end JsProof.Test262.ErmExceptions.Tests

#print axioms JsProof.Test262.ErmExceptions.lex
#print axioms JsProof.Test262.ErmExceptions.User
#print axioms JsProof.Test262.ErmExceptions.Fresh
#print axioms JsProof.Test262.ErmExceptions.Target
#print axioms JsProof.Test262.ErmExceptions.Pair
#print axioms JsProof.Test262.ErmExceptions.Program
#print axioms JsProof.Test262.ErmExceptions.failing
#print axioms JsProof.Test262.ErmExceptions.fail
#print axioms JsProof.Test262.ErmExceptions.thrown
#print axioms JsProof.Test262.ErmExceptions.Scope
#print axioms JsProof.Test262.ErmExceptions.release
#print axioms JsProof.Test262.ErmExceptions.released
#print axioms JsProof.Test262.ErmExceptions.check
#print axioms JsProof.Test262.ErmExceptions.checked
#print axioms JsProof.Test262.ErmExceptions.install
#print axioms JsProof.Test262.ErmExceptions.user
#print axioms JsProof.Test262.ErmExceptions.Raised
#print axioms JsProof.Test262.ErmExceptions.raised
#print axioms JsProof.Test262.ErmExceptions.early
#print axioms JsProof.Test262.ErmExceptions.late
#print axioms JsProof.Test262.ErmExceptions.one
#print axioms JsProof.Test262.ErmExceptions.One
#print axioms JsProof.Test262.ErmExceptions.single
#print axioms JsProof.Test262.ErmExceptions.scalar
#print axioms JsProof.Test262.ErmExceptions.refused
#print axioms JsProof.Test262.ErmExceptions.capture
#print axioms JsProof.Test262.ErmExceptions.captured
#print axioms JsProof.Test262.ErmExceptions.aliases
#print axioms JsProof.Test262.ErmExceptions.lexical
#print axioms JsProof.Test262.ErmExceptions.Lexical
#print axioms JsProof.Test262.ErmExceptions.opened
#print axioms JsProof.Test262.ErmExceptions.operations
#print axioms JsProof.Test262.ErmExceptions.startStack
#print axioms JsProof.Test262.ErmExceptions.stack_started
#print axioms JsProof.Test262.ErmExceptions.begin
#print axioms JsProof.Test262.ErmExceptions.execute
#print axioms JsProof.Test262.ErmExceptions.Drained
#print axioms JsProof.Test262.ErmExceptions.drained
#print axioms JsProof.Test262.ErmExceptions.fields
#print axioms JsProof.Test262.ErmExceptions.seen
#print axioms JsProof.Test262.ErmExceptions.pair
#print axioms JsProof.Test262.ErmExceptions.Twice
#print axioms JsProof.Test262.ErmExceptions.repeated
#print axioms JsProof.Test262.ErmExceptions.run
#print axioms JsProof.Test262.ErmExceptions.Execution
#print axioms JsProof.Test262.ErmExceptions.executed
#print axioms JsProof.Test262.ErmExceptions.Runs
#print axioms JsProof.Test262.ErmExceptions.approved
#print axioms JsProof.Test262.ErmExceptions.approved_iff
#print axioms JsProof.Test262.ErmExceptions.Decode.start
#print axioms JsProof.Test262.ErmExceptions.Decode.finish
#print axioms JsProof.Test262.ErmExceptions.Decode.usingName
#print axioms JsProof.Test262.ErmExceptions.Decode.object
#print axioms JsProof.Test262.ErmExceptions.Decode.noLine
#print axioms JsProof.Test262.ErmExceptions.Decode.endObject
#print axioms JsProof.Test262.ErmExceptions.Decode.throwing
#print axioms JsProof.Test262.ErmExceptions.Decode.normal
#print axioms JsProof.Test262.ErmExceptions.Decode.before
#print axioms JsProof.Test262.ErmExceptions.Decode.after
#print axioms JsProof.Test262.ErmExceptions.Decode.fresh
#print axioms JsProof.Test262.ErmExceptions.Decode.simple
#print axioms JsProof.Test262.ErmExceptions.Decode.role
#print axioms JsProof.Test262.ErmExceptions.Decode.declare
#print axioms JsProof.Test262.ErmExceptions.Decode.errors
#print axioms JsProof.Test262.ErmExceptions.Decode.raise
#print axioms JsProof.Test262.ErmExceptions.Decode.shared
#print axioms JsProof.Test262.ErmExceptions.Decode.body
#print axioms JsProof.Test262.ErmExceptions.Decode.field
#print axioms JsProof.Test262.ErmExceptions.Decode.inspect
#print axioms JsProof.Test262.ErmExceptions.Decode.pair
#print axioms JsProof.Test262.ErmExceptions.Decode.program
#print axioms JsProof.Test262.ErmExceptions.parse
#print axioms JsProof.Test262.ErmExceptions.Pass
#print axioms JsProof.Test262.ErmExceptions.verified
#print axioms JsProof.Test262.ErmExceptions.Pass.replay
