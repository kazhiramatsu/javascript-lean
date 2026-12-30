import Test262SmStrictPrologue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictPrologue.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : rejects false ⟨.direct, GeneratorMeta.ascii "'\\123';", []⟩ = false := by kernel_rfl
example : rejects true ⟨.direct, GeneratorMeta.ascii "'\\123';", []⟩ = true := by kernel_rfl
example : rejects true ⟨.construct, GeneratorMeta.ascii "'\\123';", []⟩ = false := by kernel_rfl
example : rejects true ⟨.construct, GeneratorMeta.ascii "'\\123';'use strict'", []⟩ = true := by kernel_rfl
example : rejects true ⟨.direct, GeneratorMeta.ascii "@", []⟩ = false := by kernel_rfl
example : finishValue ⟨[],some ⟨[],[],.done⟩⟩ = Objects.Value.object 9 := by kernel_rfl
example : Allowed true true → False := by rintro (h|h) <;> cases h

example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some true := by kernel_rfl
example : inspect true "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some false := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='note';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some true := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()\n=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = none := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some false := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('078',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some false := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('71',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some false := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\0\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some false := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(TypeError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = none := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),oops)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = none := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('@',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);" = some false := by kernel_rfl
example : inspect false "var JSMSG_DEPRECATED_OCTAL_LITERAL='number';var JSMSG_DEPRECATED_OCTAL_ESCAPE='octal';var JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE='decimal';function checkPrologue(val,msg){assert.throws(SyntaxError,()=>eval('function f(){\"'+val+'\";\"use strict\"}'),msg)}checkPrologue(\"\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkPrologue(\"\\\\55\",JSMSG_DEPRECATED_OCTAL_ESCAPE);checkPrologue(\"\\\\05\\\\9\",JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);function checkAfter(val,msg){assert.throws(SyntaxError,()=>eval(\"function g(){'use strict'\\n\"+val+\"}\"),msg)}checkAfter('071',JSMSG_DEPRECATED_OCTAL_LITERAL);checkAfter('\"\\\\1\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);checkAfter('\"\\\\8\"',JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE);checkAfter('\"\\\\8\\\\143\"',JSMSG_DEPRECATED_OCTAL_ESCAPE);fail();" = none := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = some true := by kernel_rfl
example : inspect false "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){\"use strict\";'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = none := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\0';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function g(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError2(){4;'\\2';function g(){'use strict'}}" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){(0,eval)(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = none := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g( {'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){new Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}" = none := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"'\\\\5';'use strict'\")},'A');assert.throws(SyntaxError,function(){Function(\"'\\\\1';'use strict'\")},'B');assert.throws(SyntaxError,function(){eval(\"function g(){'\\\\1';'use strict'}\")},'C');assert.throws(SyntaxError,function(){Function(\"function f(){'\\\\3';'use strict'}\")},'D');eval(\"function notAnError1(){2;'\\\\4';function g(){'use strict'}}\");Function(\"function notAnError2(){3;'\\\\7';function g(){'use strict'}}\");function notAnError3(){4;'\\2';function g(){'use strict'}}g()" = none := by kernel_rfl

end JsProof.Test262.SmStrictPrologue.Tests

#print axioms JsProof.Test262.SmStrictPrologue.lex
#print axioms JsProof.Test262.SmStrictPrologue.Route
#print axioms JsProof.Test262.SmStrictPrologue.Probe
#print axioms JsProof.Test262.SmStrictPrologue.Labels
#print axioms JsProof.Test262.SmStrictPrologue.Frame
#print axioms JsProof.Test262.SmStrictPrologue.Controls
#print axioms JsProof.Test262.SmStrictPrologue.Program
#print axioms JsProof.Test262.SmStrictPrologue.raises
#print axioms JsProof.Test262.SmStrictPrologue.literalName
#print axioms JsProof.Test262.SmStrictPrologue.octalName
#print axioms JsProof.Test262.SmStrictPrologue.decimalName
#print axioms JsProof.Test262.SmStrictPrologue.label
#print axioms JsProof.Test262.SmStrictPrologue.resolve
#print axioms JsProof.Test262.SmStrictPrologue.frame
#print axioms JsProof.Test262.SmStrictPrologue.call
#print axioms JsProof.Test262.SmStrictPrologue.many
#print axioms JsProof.Test262.SmStrictPrologue.helpers
#print axioms JsProof.Test262.SmStrictPrologue.invoke
#print axioms JsProof.Test262.SmStrictPrologue.assertion
#print axioms JsProof.Test262.SmStrictPrologue.explicit
#print axioms JsProof.Test262.SmStrictPrologue.parse
#print axioms JsProof.Test262.SmStrictPrologue.parent
#print axioms JsProof.Test262.SmStrictPrologue.input
#print axioms JsProof.Test262.SmStrictPrologue.rejects
#print axioms JsProof.Test262.SmStrictPrologue.early
#print axioms JsProof.Test262.SmStrictPrologue.Entered
#print axioms JsProof.Test262.SmStrictPrologue.Error
#print axioms JsProof.Test262.SmStrictPrologue.rejected
#print axioms JsProof.Test262.SmStrictPrologue.Error.entered
#print axioms JsProof.Test262.SmStrictPrologue.independent
#print axioms JsProof.Test262.SmStrictPrologue.Series
#print axioms JsProof.Test262.SmStrictPrologue.Series.state
#print axioms JsProof.Test262.SmStrictPrologue.Series.lookup
#print axioms JsProof.Test262.SmStrictPrologue.series_iff
#print axioms JsProof.Test262.SmStrictPrologue.dormant
#print axioms JsProof.Test262.SmStrictPrologue.valid
#print axioms JsProof.Test262.SmStrictPrologue.invalid
#print axioms JsProof.Test262.SmStrictPrologue.matchesName
#print axioms JsProof.Test262.SmStrictPrologue.matches_iff
#print axioms JsProof.Test262.SmStrictPrologue.recognized
#print axioms JsProof.Test262.SmStrictPrologue.recognized_iff
#print axioms JsProof.Test262.SmStrictPrologue.Global
#print axioms JsProof.Test262.SmStrictPrologue.fresh
#print axioms JsProof.Test262.SmStrictPrologue.install
#print axioms JsProof.Test262.SmStrictPrologue.before
#print axioms JsProof.Test262.SmStrictPrologue.after
#print axioms JsProof.Test262.SmStrictPrologue.evaluator
#print axioms JsProof.Test262.SmStrictPrologue.produced
#print axioms JsProof.Test262.SmStrictPrologue.endState
#print axioms JsProof.Test262.SmStrictPrologue.Observations
#print axioms JsProof.Test262.SmStrictPrologue.registered
#print axioms JsProof.Test262.SmStrictPrologue.controls
#print axioms JsProof.Test262.SmStrictPrologue.Successful
#print axioms JsProof.Test262.SmStrictPrologue.successful_iff
#print axioms JsProof.Test262.SmStrictPrologue.check
#print axioms JsProof.Test262.SmStrictPrologue.finishValue
#print axioms JsProof.Test262.SmStrictPrologue.Done
#print axioms JsProof.Test262.SmStrictPrologue.done_iff
#print axioms JsProof.Test262.SmStrictPrologue.Done.count
#print axioms JsProof.Test262.SmStrictPrologue.approved
#print axioms JsProof.Test262.SmStrictPrologue.Allowed
#print axioms JsProof.Test262.SmStrictPrologue.approved_iff
#print axioms JsProof.Test262.SmStrictPrologue.Pass
#print axioms JsProof.Test262.SmStrictPrologue.verified
#print axioms JsProof.Test262.SmStrictPrologue.Pass.replay
