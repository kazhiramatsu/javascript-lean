import Test262SmSuperAccess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperAccess.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : decode [115,117,112,101,114,46,116,111,83,116,114,105,110,103] = some .toString := by kernel_rfl
example : decode [92,117,48,48,55,51,117,112,101,114,46,116,111,83,116,114,105,110,103] = none := by kernel_rfl

example : inspect true "class Z{constructor(){}method(){return (()=>eval(\"super.toString;\"));}}assert.sameValue(new Z().method()(),Object.prototype.toString);" = some true := by kernel_rfl
example : inspect false "class Z{constructor(){}method(){return (()=>(eval(\"\"),super.toString));}}assert.sameValue(new Z().method()(),Object.prototype.toString);" = some true := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>({method(){(function(){eval(\"super.toString;\")})();}}).method());" = some true := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>({method(){(function(){eval(\"super.toString;\")})();}}).method());" = some true := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>({method(){(function(){eval(\"\")})();}}).method());" = some false := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>({method(){(function(){eval(\"var q=9;super.toString;\")})();}}).method());" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,()=>({method(){(function(){eval(\"super()\")})();}}).method());" = some false := by kernel_rfl
example : inspect false "class Z{constructor(){}method(){return\n(()=>eval(\"super.toString;\"));}}assert.sameValue(new Z().method()(),Object.prototype.toString);" = none := by kernel_rfl
example : inspect true "class Z{constructor(){}method(){return (()\n=>eval(\"super.toString;\"));}}assert.sameValue(new Z().method()(),Object.prototype.toString);" = none := by kernel_rfl
example : inspect true "class Z{constructor(){}method(){return (()=>(eval(\"\"),super.valueOf));}}assert.sameValue(new Z().method()(),Object.prototype.toString);" = none := by kernel_rfl
example : inspect false "class Z{constructor(){}method(){return (()=>eval(\"super.toString;\"));}}assert.sameValue(new K().method()(),Object.prototype.toString);" = none := by kernel_rfl
example : inspect false "class Z{constructor(){}method(){return (()=>eval(\"super.toString;\"));}}assert.sameValue(new Z().method()(),Z.prototype.toString);" = none := by kernel_rfl
example : inspect false "class eval{constructor(){}method(){return (()=>(eval(\"\"),super.toString));}}assert.sameValue(new Z().method()(),Object.prototype.toString);" = none := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,()=>({method(){(function(){eval(\"super.toString;\")})();}}).method());true;" = none := by kernel_rfl

end JsProof.Test262.SmSuperAccess.Tests

#print axioms JsProof.Test262.SmSuperAccess.lex
#print axioms JsProof.Test262.SmSuperAccess.Program
#print axioms JsProof.Test262.SmSuperAccess.evalArg
#print axioms JsProof.Test262.SmSuperAccess.arrow
#print axioms JsProof.Test262.SmSuperAccess.positive
#print axioms JsProof.Test262.SmSuperAccess.nested
#print axioms JsProof.Test262.SmSuperAccess.parse
#print axioms JsProof.Test262.SmSuperAccess.Source
#print axioms JsProof.Test262.SmSuperAccess.inner
#print axioms JsProof.Test262.SmSuperAccess.decode
#print axioms JsProof.Test262.SmSuperAccess.Parsed
#print axioms JsProof.Test262.SmSuperAccess.decode_iff
#print axioms JsProof.Test262.SmSuperAccess.hooks
#print axioms JsProof.Test262.SmSuperAccess.constant
#print axioms JsProof.Test262.SmSuperAccess.intrinsic
#print axioms JsProof.Test262.SmSuperAccess.root
#print axioms JsProof.Test262.SmSuperAccess.start
#print axioms JsProof.Test262.SmSuperAccess.method
#print axioms JsProof.Test262.SmSuperAccess.base
#print axioms JsProof.Test262.SmSuperAccess.prepared
#print axioms JsProof.Test262.SmSuperAccess.home
#print axioms JsProof.Test262.SmSuperAccess.installed
#print axioms JsProof.Test262.SmSuperAccess.receiver
#print axioms JsProof.Test262.SmSuperAccess.made
#print axioms JsProof.Test262.SmSuperAccess.closure
#print axioms JsProof.Test262.SmSuperAccess.heap
#print axioms JsProof.Test262.SmSuperAccess.owner
#print axioms JsProof.Test262.SmSuperAccess.chain
#print axioms JsProof.Test262.SmSuperAccess.self
#print axioms JsProof.Test262.SmSuperAccess.index
#print axioms JsProof.Test262.SmSuperAccess.pending
#print axioms JsProof.Test262.SmSuperAccess.loc
#print axioms JsProof.Test262.SmSuperAccess.inherited
#print axioms JsProof.Test262.SmSuperAccess.Lexical
#print axioms JsProof.Test262.SmSuperAccess.lexical
#print axioms JsProof.Test262.SmSuperAccess.literal
#print axioms JsProof.Test262.SmSuperAccess.holder
#print axioms JsProof.Test262.SmSuperAccess.attached
#print axioms JsProof.Test262.SmSuperAccess.container
#print axioms JsProof.Test262.SmSuperAccess.localFn
#print axioms JsProof.Test262.SmSuperAccess.nestedChain
#print axioms JsProof.Test262.SmSuperAccess.Ordinary
#print axioms JsProof.Test262.SmSuperAccess.ordinary
#print axioms JsProof.Test262.SmSuperAccess.classify
#print axioms JsProof.Test262.SmSuperAccess.evaluate
#print axioms JsProof.Test262.SmSuperAccess.engine
#print axioms JsProof.Test262.SmSuperAccess.site
#print axioms JsProof.Test262.SmSuperAccess.argument
#print axioms JsProof.Test262.SmSuperAccess.nested_error_iff
#print axioms JsProof.Test262.SmSuperAccess.not_recognized
#print axioms JsProof.Test262.SmSuperAccess.disabled
#print axioms JsProof.Test262.SmSuperAccess.arrow_eval
#print axioms JsProof.Test262.SmSuperAccess.sequence_eval
#print axioms JsProof.Test262.SmSuperAccess.nested_eval
#print axioms JsProof.Test262.SmSuperAccess.approved
#print axioms JsProof.Test262.SmSuperAccess.Runs
#print axioms JsProof.Test262.SmSuperAccess.approved_iff
#print axioms JsProof.Test262.SmSuperAccess.Pass
#print axioms JsProof.Test262.SmSuperAccess.verified
#print axioms JsProof.Test262.SmSuperAccess.both
#print axioms JsProof.Test262.SmSuperAccess.Pass.replay
