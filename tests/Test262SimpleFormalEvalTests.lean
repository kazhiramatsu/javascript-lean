import Test262SimpleFormalEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SimpleFormalEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,b){};\");});" = some true := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function arguments(){};\");});" = some true := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function foo(b,b){};\");});" = some true := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function foo(eval){};\");});" = some true := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function foo(){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use\\\\x20strict\\\";_13_1_37_s.x=function eval(a,b){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict \\\";_13_1_37_s.x=function eval(a,b){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use sloppier\\\";_13_1_37_s.x=function eval(a,b){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"_13_1_37_s.x=function eval(a,b){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,b){};void 1;\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,,b){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.y=function eval(a,b){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,b=0){};\");});" = some false := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){(0,eval)(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,b){};\");});" = none := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(TypeError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,b){};\");});" = none := by kernel_rfl
example : inspect "var _13_1_37_s={}; assert.throws(SyntaxError,function(){eval(\"\\\"use strict\\\";_13_1_37_s.x=function eval(a,b){};\");});(function(){})();" = none := by kernel_rfl

end JsProof.Test262.SimpleFormalEval.Tests

#print axioms JsProof.Test262.SimpleFormalEval.lex
#print axioms JsProof.Test262.SimpleFormalEval.Program
#print axioms JsProof.Test262.SimpleFormalEval.parse
#print axioms JsProof.Test262.SimpleFormalEval.inner
#print axioms JsProof.Test262.SimpleFormalEval.decode
#print axioms JsProof.Test262.SimpleFormalEval.Parsed
#print axioms JsProof.Test262.SimpleFormalEval.decode_iff
#print axioms JsProof.Test262.SimpleFormalEval.slot
#print axioms JsProof.Test262.SimpleFormalEval.reserved
#print axioms JsProof.Test262.SimpleFormalEval.allocated
#print axioms JsProof.Test262.SimpleFormalEval.posted
#print axioms JsProof.Test262.SimpleFormalEval.during
#print axioms JsProof.Test262.SimpleFormalEval.Ready
#print axioms JsProof.Test262.SimpleFormalEval.ready
#print axioms JsProof.Test262.SimpleFormalEval.Resolution
#print axioms JsProof.Test262.SimpleFormalEval.store
#print axioms JsProof.Test262.SimpleFormalEval.perform
#print axioms JsProof.Test262.SimpleFormalEval.early_iff
#print axioms JsProof.Test262.SimpleFormalEval.written
#print axioms JsProof.Test262.SimpleFormalEval.permitted
#print axioms JsProof.Test262.SimpleFormalEval.approved
#print axioms JsProof.Test262.SimpleFormalEval.Effects
#print axioms JsProof.Test262.SimpleFormalEval.approved_iff
#print axioms JsProof.Test262.SimpleFormalEval.Pass
#print axioms JsProof.Test262.SimpleFormalEval.verified
#print axioms JsProof.Test262.SimpleFormalEval.Pass.replay
