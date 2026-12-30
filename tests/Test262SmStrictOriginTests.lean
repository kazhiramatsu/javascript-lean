import Test262SmStrictOrigin
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictOrigin.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : magnitude (GeneratorMeta.ascii "075") = some 61 := by kernel_rfl
example : magnitude (GeneratorMeta.ascii "09") = none := by kernel_rfl

example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);\nassert.sameValue(testLenientAndStrict(\"eval('\\\"use strict\\\"; 023')\",raisesException(SyntaxError),raisesException(SyntaxError)),true);\nassert.sameValue(testLenientAndStrict(\"var evil = eval;evil('037');\",completesNormally,completesNormally),true);\nassert.sameValue(completesNormally(\"Function('011')\"),true);\nassert.sameValue(raisesException(SyntaxError)(\"Function('\\\"use strict\\\"; 01')\"),true);\nvar call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);\nassert.sameValue(testLenientAndStrict(\"eval('\\\"use strict\\\"; 023')\",raisesException(SyntaxError),raisesException(SyntaxError)),true);\nassert.sameValue(testLenientAndStrict(\"var evil = eval;evil('037');\",completesNormally,completesNormally),true);\nassert.sameValue(completesNormally(\"Function('011')\"),true);\nassert.sameValue(raisesException(SyntaxError)(\"Function('\\\"use strict\\\"; 01')\"),true);\nvar call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some true := by kernel_rfl
example : inspect true "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(true,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some true := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'\"use strict\"; eval_this=this;'); assert.sameValue(call_this,eval_this);" = some true := by kernel_rfl
example : inspect false "var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(testLenientAndStrict(\"var evil=eval;evil('017')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect true "assert.sameValue(raisesException(SyntaxError)(\"Function('077')\"),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",raisesException(SyntaxError),raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,completesNormally),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('019')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('01a')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('0000000000')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'call_this=this;'); assert.sameValue(call_this,eval_this);" = some false := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ evil(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = none := by kernel_rfl
example : inspect true "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=false; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);" = none := by kernel_rfl
example : inspect true "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,call_this);" = none := by kernel_rfl
example : inspect false "assert.sameValue(testLenientAndStrict(\"eval('071')\",completesNormally,raisesException(SyntaxError)),true);var call_this,eval_this; function f(code){ eval(code); call_this=this; } f.call(false,'eval_this=this;'); assert.sameValue(call_this,eval_this);4;" = none := by kernel_rfl

end JsProof.Test262.SmStrictOrigin.Tests

#print axioms JsProof.Test262.SmStrictOrigin.lex
#print axioms JsProof.Test262.SmStrictOrigin.scheme
#print axioms JsProof.Test262.SmStrictOrigin.piece
#print axioms JsProof.Test262.SmStrictOrigin.Program
#print axioms JsProof.Test262.SmStrictOrigin.rows
#print axioms JsProof.Test262.SmStrictOrigin.parse
#print axioms JsProof.Test262.SmStrictOrigin.Via
#print axioms JsProof.Test262.SmStrictOrigin.Invocation
#print axioms JsProof.Test262.SmStrictOrigin.read
#print axioms JsProof.Test262.SmStrictOrigin.Via.input
#print axioms JsProof.Test262.SmStrictOrigin.Via.parent
#print axioms JsProof.Test262.SmStrictOrigin.Octal
#print axioms JsProof.Test262.SmStrictOrigin.Octal.body
#print axioms JsProof.Test262.SmStrictOrigin.magnitude
#print axioms JsProof.Test262.SmStrictOrigin.digits
#print axioms JsProof.Test262.SmStrictOrigin.form
#print axioms JsProof.Test262.SmStrictOrigin.recognize
#print axioms JsProof.Test262.SmStrictOrigin.Recognized
#print axioms JsProof.Test262.SmStrictOrigin.recognized_iff
#print axioms JsProof.Test262.SmStrictOrigin.Octal.invalid
#print axioms JsProof.Test262.SmStrictOrigin.legacy
#print axioms JsProof.Test262.SmStrictOrigin.valid_iff
#print axioms JsProof.Test262.SmStrictOrigin.Invocation.inherits
#print axioms JsProof.Test262.SmStrictOrigin.policy
#print axioms JsProof.Test262.SmStrictOrigin.engine
#print axioms JsProof.Test262.SmStrictOrigin.completion
#print axioms JsProof.Test262.SmStrictOrigin.evaluated
#print axioms JsProof.Test262.SmStrictOrigin.denied
#print axioms JsProof.Test262.SmStrictOrigin.Dispatch
#print axioms JsProof.Test262.SmStrictOrigin.dispatched
#print axioms JsProof.Test262.SmStrictOrigin.expects
#print axioms JsProof.Test262.SmStrictOrigin.detects
#print axioms JsProof.Test262.SmStrictOrigin.oracle
#print axioms JsProof.Test262.SmStrictOrigin.Checked
#print axioms JsProof.Test262.SmStrictOrigin.correct
#print axioms JsProof.Test262.SmStrictOrigin.Captures
#print axioms JsProof.Test262.SmStrictOrigin.copied
#print axioms JsProof.Test262.SmStrictOrigin.binding
#print axioms JsProof.Test262.SmStrictOrigin.direct
#print axioms JsProof.Test262.SmStrictOrigin.function
#print axioms JsProof.Test262.SmStrictOrigin.receiver
#print axioms JsProof.Test262.SmStrictOrigin.Preserved
#print axioms JsProof.Test262.SmStrictOrigin.receiver_iff
#print axioms JsProof.Test262.SmStrictOrigin.approved
#print axioms JsProof.Test262.SmStrictOrigin.Runs
#print axioms JsProof.Test262.SmStrictOrigin.approved_iff
#print axioms JsProof.Test262.SmStrictOrigin.Runs.each
#print axioms JsProof.Test262.SmStrictOrigin.Pass
#print axioms JsProof.Test262.SmStrictOrigin.verified
#print axioms JsProof.Test262.SmStrictOrigin.both
#print axioms JsProof.Test262.SmStrictOrigin.Pass.replay
