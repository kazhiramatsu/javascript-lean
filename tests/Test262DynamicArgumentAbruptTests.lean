import Test262Reflexivity
import Test262DynamicArgumentAbrupt
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace JsProof.Test262.DynamicArgumentAbrupt.Tests

private def intro := "const local={get bad(){throw new Test262Error('oops')}}"
private def call := "assert.throws(Test262Error,function(){import(local.bad);},'one');"
private def absent (x : String) :=
  "assert.throws(ReferenceError,function(){import(" ++ x ++ ");},'two');"

private def script := intro ++ "\n" ++ call ++ absent "absentHere"

theorem both : ∀ strict, Pass strict script := sound (by kernel_rfl)
theorem bound : check (intro ++ ";" ++ call ++ absent "local") = false := by kernel_rfl
theorem global : check (intro ++ ";" ++ call ++ absent "assert") = false := by kernel_rfl
theorem function_local : check (intro ++ ";" ++ call ++ absent "arguments") = false :=
  by kernel_rfl
theorem no_asi : check (intro ++ call ++ absent "absentHere") = false := by kernel_rfl
theorem newline : check ("const local={get bad(){throw/*\n*/new Test262Error('oops')}};" ++
    call ++ absent "absentHere") = false := by kernel_rfl
theorem other_key : check (intro ++ ";assert.throws(Test262Error,function(){import(local.other);},'1');" ++
    absent "absentHere") = false := by kernel_rfl
theorem wrong_constructor : check (intro ++ ";" ++ call ++
    "assert.throws(Test262Error,function(){import(absentHere);},'two');") = false :=
  by kernel_rfl
theorem trailing : check (script ++ "import('lost');") = false := by kernel_rfl

end JsProof.Test262.DynamicArgumentAbrupt.Tests

#print axioms JsProof.Test262.DynamicArgumentAbrupt.Subject
#print axioms JsProof.Test262.DynamicArgumentAbrupt.declaration
#print axioms JsProof.Test262.DynamicArgumentAbrupt.initialized
#print axioms JsProof.Test262.DynamicArgumentAbrupt.prepare
#print axioms JsProof.Test262.DynamicArgumentAbrupt.prepared
#print axioms JsProof.Test262.DynamicArgumentAbrupt.references
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Heap
#print axioms JsProof.Test262.DynamicArgumentAbrupt.getterKey
#print axioms JsProof.Test262.DynamicArgumentAbrupt.descriptor
#print axioms JsProof.Test262.DynamicArgumentAbrupt.realm
#print axioms JsProof.Test262.DynamicArgumentAbrupt.customError
#print axioms JsProof.Test262.DynamicArgumentAbrupt.referenceError
#print axioms JsProof.Test262.DynamicArgumentAbrupt.calls
#print axioms JsProof.Test262.DynamicArgumentAbrupt.afterGetter
#print axioms JsProof.Test262.DynamicArgumentAbrupt.afterBoth
#print axioms JsProof.Test262.DynamicArgumentAbrupt.propertyRead
#print axioms JsProof.Test262.DynamicArgumentAbrupt.constructors
#print axioms JsProof.Test262.DynamicArgumentAbrupt.resume
#print axioms JsProof.Test262.DynamicArgumentAbrupt.abrupt
#print axioms JsProof.Test262.DynamicArgumentAbrupt.regular
#print axioms JsProof.Test262.DynamicArgumentAbrupt.asValue
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Observation
#print axioms JsProof.Test262.DynamicArgumentAbrupt.first
#print axioms JsProof.Test262.DynamicArgumentAbrupt.second
#print axioms JsProof.Test262.DynamicArgumentAbrupt.evaluated
#print axioms JsProof.Test262.DynamicArgumentAbrupt.catches
#print axioms JsProof.Test262.DynamicArgumentAbrupt.catches_first
#print axioms JsProof.Test262.DynamicArgumentAbrupt.catches_second
#print axioms JsProof.Test262.DynamicArgumentAbrupt.run
#print axioms JsProof.Test262.DynamicArgumentAbrupt.preserved
#print axioms JsProof.Test262.DynamicArgumentAbrupt.assertion
#print axioms JsProof.Test262.DynamicArgumentAbrupt.finish
#print axioms JsProof.Test262.DynamicArgumentAbrupt.beforeBrace
#print axioms JsProof.Test262.DynamicArgumentAbrupt.statementEnd
#print axioms JsProof.Test262.DynamicArgumentAbrupt.parse
#print axioms JsProof.Test262.DynamicArgumentAbrupt.readSource
#print axioms JsProof.Test262.DynamicArgumentAbrupt.decoded
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Subject.allowed
#print axioms JsProof.Test262.DynamicArgumentAbrupt.check
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Completed
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Pass
#print axioms JsProof.Test262.DynamicArgumentAbrupt.sound
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Completed.no_host
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Completed.fresh_realm
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.both
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.bound
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.global
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.function_local
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.no_asi
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.newline
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.other_key
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.wrong_constructor
#print axioms JsProof.Test262.DynamicArgumentAbrupt.Tests.trailing
