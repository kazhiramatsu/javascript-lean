import Test262SmStrictBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictBindings.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "var f=function assignSelfStrict(){\"use strict\";assignSelfStrict=5;};assert.throws(TypeError,f);var assignSelf=38;var f2=function assignSelf(){assignSelf=6;};f2();assert.sameValue(assignSelf,38);" = some true := by kernel_rfl
example : inspect true "var f=function assignSelfStrict(){\"use strict\";assignSelfStrict=5;};assert.throws(TypeError,f);var assignSelf=38;var f2=function assignSelf(){assignSelf=6;};f2();assert.sameValue(assignSelf,38);" = some false := by kernel_rfl
example : inspect false "var f=function assignSelfStrict(){\"use strict\";assignSelfStrict=5;};assert.throws(TypeError,f);var assignSelf=38;var f2=function assignSelf(){assignSelf=6;};f2();assert.sameValue(assignSelf,6);" = some false := by kernel_rfl
example : inspect false "var f=function assignSelfStrict(){\"use strict\";assignSelfStrict=5;};assert.throws(TypeError,f);var assignSelf=38;var f2=function assignSelf(){global=6;};f2();assert.sameValue(assignSelf,38);" = none := by kernel_rfl
example : inspect false "var f=function assignSelfStrict(){\"use strict\";assignSelfStrict=5;};assert.throws(ReferenceError,f);var assignSelf=38;var f2=function assignSelf(){assignSelf=6;};f2();assert.sameValue(assignSelf,38);" = none := by kernel_rfl
example : inspect true "function f(a3,a2){\"use strict\";var v4,v3,v5,a2,v4;}" = some true := by kernel_rfl
example : inspect false "function f(a3,a2){\"use strict\";var v4,v3,v5,a2,v4;}" = some true := by kernel_rfl
example : inspect true "function f(a3,a3){\"use strict\";var v4,v3,v5,a2,v4;}" = some false := by kernel_rfl
example : inspect false "function f(a3,a2){\"use strict\";var v4,arguments,v5,a2,v4;}" = some false := by kernel_rfl
example : inspect false "function f(eval,a2){\"use strict\";var v4,v3,v5,a2,v4;}" = some false := by kernel_rfl
example : inspect false "function f(a3,a2){\"use\\x20strict\";var v4,v3,v5,a2,v4;}" = none := by kernel_rfl
example : inspect false "let let_declared;let_declared=82;" = some true := by kernel_rfl
example : inspect true "let let_declared;let_declared=82;" = some true := by kernel_rfl
example : inspect false "let let_declared;elsewhere=82;" = none := by kernel_rfl
example : inspect true "let let_declared;let_declared=82;;z;" = none := by kernel_rfl

end JsProof.Test262.SmStrictBindings.Tests

#print axioms JsProof.Test262.SmStrictBindings.lex
#print axioms JsProof.Test262.SmStrictBindings.Self
#print axioms JsProof.Test262.SmStrictBindings.Program
#print axioms JsProof.Test262.SmStrictBindings.lexical
#print axioms JsProof.Test262.SmStrictBindings.permitted
#print axioms JsProof.Test262.SmStrictBindings.names
#print axioms JsProof.Test262.SmStrictBindings.formals
#print axioms JsProof.Test262.SmStrictBindings.expression
#print axioms JsProof.Test262.SmStrictBindings.callee
#print axioms JsProof.Test262.SmStrictBindings.parse
#print axioms JsProof.Test262.SmStrictBindings.base
#print axioms JsProof.Test262.SmStrictBindings.setup
#print axioms JsProof.Test262.SmStrictBindings.initialized
#print axioms JsProof.Test262.SmStrictBindings.mutable
#print axioms JsProof.Test262.SmStrictBindings.Local
#print axioms JsProof.Test262.SmStrictBindings.allowed
#print axioms JsProof.Test262.SmStrictBindings.immutableName
#print axioms JsProof.Test262.SmStrictBindings.Shadow
#print axioms JsProof.Test262.SmStrictBindings.immutable
#print axioms JsProof.Test262.SmStrictBindings.Store
#print axioms JsProof.Test262.SmStrictBindings.allocate
#print axioms JsProof.Test262.SmStrictBindings.noCalls
#print axioms JsProof.Test262.SmStrictBindings.Made
#print axioms JsProof.Test262.SmStrictBindings.made
#print axioms JsProof.Test262.SmStrictBindings.form
#print axioms JsProof.Test262.SmStrictBindings.checkedForm
#print axioms JsProof.Test262.SmStrictBindings.bound
#print axioms JsProof.Test262.SmStrictBindings.Declares
#print axioms JsProof.Test262.SmStrictBindings.formal_iff
#print axioms JsProof.Test262.SmStrictBindings.declaration
#print axioms JsProof.Test262.SmStrictBindings.body
#print axioms JsProof.Test262.SmStrictBindings.body_result
#print axioms JsProof.Test262.SmStrictBindings.first
#print axioms JsProof.Test262.SmStrictBindings.second
#print axioms JsProof.Test262.SmStrictBindings.runSelf
#print axioms JsProof.Test262.SmStrictBindings.SelfRun
#print axioms JsProof.Test262.SmStrictBindings.ranSelf
#print axioms JsProof.Test262.SmStrictBindings.approved
#print axioms JsProof.Test262.SmStrictBindings.Runs
#print axioms JsProof.Test262.SmStrictBindings.approved_iff
#print axioms JsProof.Test262.SmStrictBindings.Pass
#print axioms JsProof.Test262.SmStrictBindings.verified
#print axioms JsProof.Test262.SmStrictBindings.both
#print axioms JsProof.Test262.SmStrictBindings.Statement
#print axioms JsProof.Test262.SmStrictBindings.scriptValue
#print axioms JsProof.Test262.SmStrictBindings.expected
#print axioms JsProof.Test262.SmStrictBindings.completion
#print axioms JsProof.Test262.SmStrictBindings.Pass.replay
