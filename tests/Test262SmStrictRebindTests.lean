import Test262SmStrictRebind
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictRebind.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';try{}catch(arguments){}}\",\"function g(){'use strict';try{}catch(arguments){}}\",\"function g(){'use strict';return (arguments for(arguments of [7,5,8]));}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some true := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';let eval=2;}\",\"function g(){'use strict';var arguments=9;}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some true := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';let x=7;}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some false := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';return [eval\\\\nfor(eval in {a:2})];}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some false := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';return (eval for(arguments in {a:1}));}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some false := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use\\\\x20strict';try{}catch(arguments){}}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some false := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';try{}catch(arguments){}}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i\n++)testString(BadSyntaxStrings[i],i);" = none := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';try{}catch(arguments){}}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(i);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = none := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';try{}catch(arguments){}}\"];function testString(s,i){assert.throws(TypeError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = none := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';try{}catch(arguments){}}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<=BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = none := by kernel_rfl
example : inspect "var BadSyntaxStrings=[];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = none := by kernel_rfl
example : inspect "var BadSyntaxStrings=[\"function g(){'use strict';return [eval\\nfor(eval in {a:2})];}\"];function testString(s,i){assert.throws(SyntaxError,function(){eval(s);});}for(var i=0;i<BadSyntaxStrings.length;i++)testString(BadSyntaxStrings[i],i);" = some false := by kernel_rfl


end JsProof.Test262.SmStrictRebind.Tests

#print axioms JsProof.Test262.SmStrictRebind.less
#print axioms JsProof.Test262.SmStrictRebind.piece
#print axioms JsProof.Test262.SmStrictRebind.scheme
#print axioms JsProof.Test262.SmStrictRebind.lex
#print axioms JsProof.Test262.SmStrictRebind.Program
#print axioms JsProof.Test262.SmStrictRebind.codes
#print axioms JsProof.Test262.SmStrictRebind.parse
#print axioms JsProof.Test262.SmStrictRebind.Reason
#print axioms JsProof.Test262.SmStrictRebind.permitted
#print axioms JsProof.Test262.SmStrictRebind.keyword
#print axioms JsProof.Test262.SmStrictRebind.assignment
#print axioms JsProof.Test262.SmStrictRebind.iteration
#print axioms JsProof.Test262.SmStrictRebind.binding
#print axioms JsProof.Test262.SmStrictRebind.adjacent
#print axioms JsProof.Test262.SmStrictRebind.inner
#print axioms JsProof.Test262.SmStrictRebind.pair
#print axioms JsProof.Test262.SmStrictRebind.Defect
#print axioms JsProof.Test262.SmStrictRebind.defect
#print axioms JsProof.Test262.SmStrictRebind.bad
#print axioms JsProof.Test262.SmStrictRebind.Invalid
#print axioms JsProof.Test262.SmStrictRebind.bad_iff
#print axioms JsProof.Test262.SmStrictRebind.unsupported
#print axioms JsProof.Test262.SmStrictRebind.Step
#print axioms JsProof.Test262.SmStrictRebind.Loop
#print axioms JsProof.Test262.SmStrictRebind.Loop.checks
#print axioms JsProof.Test262.SmStrictRebind.Loop.each
#print axioms JsProof.Test262.SmStrictRebind.enter
#print axioms JsProof.Test262.SmStrictRebind.approved
#print axioms JsProof.Test262.SmStrictRebind.Runs
#print axioms JsProof.Test262.SmStrictRebind.all_iff
#print axioms JsProof.Test262.SmStrictRebind.approved_iff
#print axioms JsProof.Test262.SmStrictRebind.Runs.count
#print axioms JsProof.Test262.SmStrictRebind.Pass
#print axioms JsProof.Test262.SmStrictRebind.verified
#print axioms JsProof.Test262.SmStrictRebind.Pass.replay
