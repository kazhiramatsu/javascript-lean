import Test262DirectiveEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.DirectiveEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var err=null;try{eval(\"'use strict';var public=19;var anotherVariableNotReserveWord=24;\");}catch(e){err=e;}assert(err instanceof SyntaxError,\"expected\");assert.sameValue(typeof public,'undefined');assert.sameValue(typeof anotherVariableNotReserveWord,'undefined');" = some true := by kernel_rfl
example : inspect "var err=null;try{eval(\"var public=19;'use strict';var anotherVariableNotReserveWord=24;\");}catch(e){err=e;}assert(err instanceof SyntaxError,\"expected\");assert.sameValue(typeof public,'undefined');assert.sameValue(typeof anotherVariableNotReserveWord,'undefined');" = some false := by kernel_rfl
example : inspect "var err=null;try{eval(\"'use strict'\\nvar public=19;\");}catch(e){err=e;}assert(err instanceof SyntaxError,\"expected\");assert.sameValue(typeof public,'undefined');assert.sameValue(typeof anotherVariableNotReserveWord,'undefined');" = some true := by kernel_rfl
example : inspect "var err=null;try{eval(\"'use strict'var public=19;\");}catch(e){err=e;}assert(err instanceof SyntaxError,\"expected\");assert.sameValue(typeof public,'undefined');assert.sameValue(typeof anotherVariableNotReserveWord,'undefined');" = some false := by kernel_rfl
example : inspect "eval(\"var public=19;'use strict';var anotherVariableNotReserveWord=24;\");assert.sameValue(public,19);assert.sameValue(anotherVariableNotReserveWord,24);" = some true := by kernel_rfl
example : inspect "eval(\"var public=19;var anotherVariableNotReserveWord=24;'use strict';\");assert.sameValue(public,19);assert.sameValue(anotherVariableNotReserveWord,23);" = some false := by kernel_rfl
example : inspect "eval(\"'use\\\\x20strict';var public=19;var anotherVariableNotReserveWord=24;\");assert.sameValue(public,19);assert.sameValue(anotherVariableNotReserveWord,24);" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){'use strict';'use strict';eval(\"var public=19;\");});" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){'use\\x20strict';eval(\"var public=19;\");});" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){eval(\"'use strict';var public=19;junk;\");});" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){'use strict';eval(\"public=3;\");});" = some false := by kernel_rfl
example : inspect "function testcase(){'use strict';var funObj = new Function(\"a\",\"eval(\\\"public=27;\\\");\");funObj();} testcase();" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){'use strict';var funObj = new Function(\"a\",\"eval(\\\"public=27;\\\");\");funObj();});" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){var funObj = new Function(\"a\",\"'use strict';eval(\\\"public=27;\\\");\");funObj();});" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){var funObj = new Function(\"a\",\"'use\\\\x20strict';eval(\\\"public=27;\\\");\");funObj();});" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){var funObj = new Function(\"a\",\"eval(\\\"'use strict';public=2;\\\");\");funObj();});" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){'use strict';var funObj = new Function(\"eval\",\"eval(\\\"public=27;\\\");\");funObj();});" = none := by kernel_rfl
example : inspect "var funObj = new Function(\"a\",\"eval(\\\"public=27;\\\");'use strict';anotherVariable=42;\");funObj();assert.sameValue(public,27);assert.sameValue(anotherVariable,42);" = some true := by kernel_rfl
example : inspect "var funObj = new Function(\"a\",\"eval(\\\"public=27;\\\");anotherVariable=42;'use strict';\");funObj();assert.sameValue(public,28);assert.sameValue(anotherVariable,42);" = some false := by kernel_rfl
example : inspect "function testcase(){'use strict';var funObj = new Function(\"a\",\"eval(\\\"var public=4;\\\");\");funObj();} testcase();" = some false := by kernel_rfl
example : inspect "function testcase(){'use strict';var funObj = new Function(\"a\",\"'use strict';eval(\\\"public=27;\\\");\");funObj();} testcase();" = some false := by kernel_rfl
example : inspect "function testcase(){'use strict';var funObj = new Function(\"a\",\"eval(\\\"public=27;\\\");unknown();\");funObj();} testcase();" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){'use strict';(0,eval)('var public=3;');});" = none := by kernel_rfl
example : inspect "var err=null;try{eval(\"'use strict';var public=19;\");}catch(e){err=e;}assert(err instanceof TypeError,\"expected\");assert.sameValue(typeof public,'undefined');assert.sameValue(typeof anotherVariableNotReserveWord,'undefined');" = none := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){var funObj = new Function(\"a\",\"eval(\\\"public=27;\\\");anotherVariable=42;\");});" = none := by kernel_rfl

end JsProof.Test262.DirectiveEval.Tests

#print axioms JsProof.Test262.DirectiveEval.pubKey
#print axioms JsProof.Test262.DirectiveEval.extraKey
#print axioms JsProof.Test262.DirectiveEval.lastKey
#print axioms JsProof.Test262.DirectiveEval.word
#print axioms JsProof.Test262.DirectiveEval.Inner
#print axioms JsProof.Test262.DirectiveEval.inner
#print axioms JsProof.Test262.DirectiveEval.readInner
#print axioms JsProof.Test262.DirectiveEval.Parsed
#print axioms JsProof.Test262.DirectiveEval.recovered
#print axioms JsProof.Test262.DirectiveEval.decode
#print axioms JsProof.Test262.DirectiveEval.statementList
#print axioms JsProof.Test262.DirectiveEval.declareAll
#print axioms JsProof.Test262.DirectiveEval.execute
#print axioms JsProof.Test262.DirectiveEval.engine
#print axioms JsProof.Test262.DirectiveEval.invoke
#print axioms JsProof.Test262.DirectiveEval.role
#print axioms JsProof.Test262.DirectiveEval.public_iff
#print axioms JsProof.Test262.DirectiveEval.unsupported
#print axioms JsProof.Test262.DirectiveEval.blocked
#print axioms JsProof.Test262.DirectiveEval.rejected
#print axioms JsProof.Test262.DirectiveEval.initial
#print axioms JsProof.Test262.DirectiveEval.inserted
#print axioms JsProof.Test262.DirectiveEval.normalState
#print axioms JsProof.Test262.DirectiveEval.normalResult
#print axioms JsProof.Test262.DirectiveEval.executed
#print axioms JsProof.Test262.DirectiveEval.writes
#print axioms JsProof.Test262.DirectiveEval.completed
#print axioms JsProof.Test262.DirectiveEval.delivered
#print axioms JsProof.Test262.DirectiveEval.returned
#print axioms JsProof.Test262.DirectiveEval.Entered
#print axioms JsProof.Test262.DirectiveEval.performed
#print axioms JsProof.Test262.DirectiveEval.no_declarations
#print axioms JsProof.Test262.DirectiveEval.installed
#print axioms JsProof.Test262.DirectiveEval.retained
#print axioms JsProof.Test262.DirectiveEval.evalCall
#print axioms JsProof.Test262.DirectiveEval.Generated
#print axioms JsProof.Test262.DirectiveEval.bodyTokens
#print axioms JsProof.Test262.DirectiveEval.readFunction
#print axioms JsProof.Test262.DirectiveEval.identity
#print axioms JsProof.Test262.DirectiveEval.Created
#print axioms JsProof.Test262.DirectiveEval.created
#print axioms JsProof.Test262.DirectiveEval.Generated.mode
#print axioms JsProof.Test262.DirectiveEval.independent
#print axioms JsProof.Test262.DirectiveEval.strict_generated
#print axioms JsProof.Test262.DirectiveEval.after
#print axioms JsProof.Test262.DirectiveEval.finish
#print axioms JsProof.Test262.DirectiveEval.writes_after
#print axioms JsProof.Test262.DirectiveEval.call
#print axioms JsProof.Test262.DirectiveEval.invoked
#print axioms JsProof.Test262.DirectiveEval.Claim
#print axioms JsProof.Test262.DirectiveEval.Program
#print axioms JsProof.Test262.DirectiveEval.Claim.valid
#print axioms JsProof.Test262.DirectiveEval.approved
#print axioms JsProof.Test262.DirectiveEval.Fault
#print axioms JsProof.Test262.DirectiveEval.identity_check
#print axioms JsProof.Test262.DirectiveEval.Saw
#print axioms JsProof.Test262.DirectiveEval.Direct
#print axioms JsProof.Test262.DirectiveEval.direct_ok
#print axioms JsProof.Test262.DirectiveEval.madeResult
#print axioms JsProof.Test262.DirectiveEval.Constructed
#print axioms JsProof.Test262.DirectiveEval.built_ok
#print axioms JsProof.Test262.DirectiveEval.lex
#print axioms JsProof.Test262.DirectiveEval.construct
#print axioms JsProof.Test262.DirectiveEval.thrown
#print axioms JsProof.Test262.DirectiveEval.absent
#print axioms JsProof.Test262.DirectiveEval.caught
#print axioms JsProof.Test262.DirectiveEval.inherited
#print axioms JsProof.Test262.DirectiveEval.globals
#print axioms JsProof.Test262.DirectiveEval.parse
#print axioms JsProof.Test262.DirectiveEval.Observed
#print axioms JsProof.Test262.DirectiveEval.approved_iff
#print axioms JsProof.Test262.DirectiveEval.Pass
#print axioms JsProof.Test262.DirectiveEval.verified
#print axioms JsProof.Test262.DirectiveEval.Pass.replay
#print axioms JsProof.Test262.DirectiveEval.no_injected_directive
