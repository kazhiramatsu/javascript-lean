import Test262SmGeneratorRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmGeneratorRows.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : (evaluated true {} [⟨9,4,some 2⟩]).outer.foo = none := by kernel_rfl
example : (evaluated false {} [⟨9,4,some 2⟩]).outer.foo = some 9 := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = some true := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,0,6;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[9,8],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter1){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}!\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield\ntest;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = none := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,baz] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = none := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,0]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter2){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = none := by kernel_rfl
example : inspect "var BUGNUMBER=75;var summary='x';var actual='';var expect='';test();function test(){var list1=[[8,9],[1,2]];var list2=[[3,6,10]];expect='8,9;1,2;';actual='';for(var [foo,bar] of list1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#1');expect='3,6,0;';actual='';for(var [foo,bar,baz] of list2){actual+=foo+','+bar+','+baz+';';}assert.sameValue(expect,actual,summary+'#2');function *gen(list){for(var test of list){yield test;}}var iter1=gen(list1);expect='8,9;1,2;';actual='';for(var [foo,bar] of iter1){actual+=foo+','+bar+';';}assert.sameValue(expect,actual,summary+'#3');var iter2=gen(list2);expect='3,6,0;';actual='';try{eval(\"fo\"+\"r(var [foo,bar,\"+\"baz] of iter2){actual+=foo+','+bar+','+baz+';';}\");}catch(ex){actual=ex+'';}assert.sameValue(expect,actual,summary+'#4');}" = some false := by kernel_rfl

end JsProof.Test262.SmGeneratorRows.Tests

#print axioms JsProof.Test262.SmGeneratorRows.Row
#print axioms JsProof.Test262.SmGeneratorRows.Row.fields
#print axioms JsProof.Test262.SmGeneratorRows.Row.bounded
#print axioms JsProof.Test262.SmGeneratorRows.Row.valid
#print axioms JsProof.Test262.SmGeneratorRows.valid
#print axioms JsProof.Test262.SmGeneratorRows.Row.text
#print axioms JsProof.Test262.SmGeneratorRows.joined
#print axioms JsProof.Test262.SmGeneratorRows.Digit
#print axioms JsProof.Test262.SmGeneratorRows.digit
#print axioms JsProof.Test262.SmGeneratorRows.Converted
#print axioms JsProof.Test262.SmGeneratorRows.converted
#print axioms JsProof.Test262.SmGeneratorRows.Prints
#print axioms JsProof.Test262.SmGeneratorRows.prints
#print axioms JsProof.Test262.SmGeneratorRows.Prints.result
#print axioms JsProof.Test262.SmGeneratorRows.layout
#print axioms JsProof.Test262.SmGeneratorRows.Take
#print axioms JsProof.Test262.SmGeneratorRows.take_before_done
#print axioms JsProof.Test262.SmGeneratorRows.returnRealm
#print axioms JsProof.Test262.SmGeneratorRows.call
#print axioms JsProof.Test262.SmGeneratorRows.UnchangedClose
#print axioms JsProof.Test262.SmGeneratorRows.close
#print axioms JsProof.Test262.SmGeneratorRows.Linked
#print axioms JsProof.Test262.SmGeneratorRows.Preserves
#print axioms JsProof.Test262.SmGeneratorRows.Linked.keep
#print axioms JsProof.Test262.SmGeneratorRows.Linked.size
#print axioms JsProof.Test262.SmGeneratorRows.Allocated
#print axioms JsProof.Test262.SmGeneratorRows.build
#print axioms JsProof.Test262.SmGeneratorRows.Unpacked
#print axioms JsProof.Test262.SmGeneratorRows.unpack
#print axioms JsProof.Test262.SmGeneratorRows.Matrix
#print axioms JsProof.Test262.SmGeneratorRows.materialized
#print axioms JsProof.Test262.SmGeneratorRows.make
#print axioms JsProof.Test262.SmGeneratorRows.host
#print axioms JsProof.Test262.SmGeneratorRows.resume
#print axioms JsProof.Test262.SmGeneratorRows.body
#print axioms JsProof.Test262.SmGeneratorRows.State
#print axioms JsProof.Test262.SmGeneratorRows.start
#print axioms JsProof.Test262.SmGeneratorRows.Yields
#print axioms JsProof.Test262.SmGeneratorRows.yielded
#print axioms JsProof.Test262.SmGeneratorRows.Yields.unique
#print axioms JsProof.Test262.SmGeneratorRows.lex
#print axioms JsProof.Test262.SmGeneratorRows.Check
#print axioms JsProof.Test262.SmGeneratorRows.Program
#print axioms JsProof.Test262.SmGeneratorRows.row
#print axioms JsProof.Test262.SmGeneratorRows.rows
#print axioms JsProof.Test262.SmGeneratorRows.loop
#print axioms JsProof.Test262.SmGeneratorRows.decoded
#print axioms JsProof.Test262.SmGeneratorRows.init
#print axioms JsProof.Test262.SmGeneratorRows.assertion
#print axioms JsProof.Test262.SmGeneratorRows.check
#print axioms JsProof.Test262.SmGeneratorRows.applyTo
#print axioms JsProof.Test262.SmGeneratorRows.parse
#print axioms JsProof.Test262.SmGeneratorRows.Both
#print axioms JsProof.Test262.SmGeneratorRows.both
#print axioms JsProof.Test262.SmGeneratorRows.Bindings
#print axioms JsProof.Test262.SmGeneratorRows.assign
#print axioms JsProof.Test262.SmGeneratorRows.locals
#print axioms JsProof.Test262.SmGeneratorRows.Scope
#print axioms JsProof.Test262.SmGeneratorRows.evaluated
#print axioms JsProof.Test262.SmGeneratorRows.direct
#print axioms JsProof.Test262.SmGeneratorRows.Valid
#print axioms JsProof.Test262.SmGeneratorRows.comparison
#print axioms JsProof.Test262.SmGeneratorRows.agrees
#print axioms JsProof.Test262.SmGeneratorRows.Checked
#print axioms JsProof.Test262.SmGeneratorRows.checked_iff
#print axioms JsProof.Test262.SmGeneratorRows.Runs
#print axioms JsProof.Test262.SmGeneratorRows.approved
#print axioms JsProof.Test262.SmGeneratorRows.approved_iff
#print axioms JsProof.Test262.SmGeneratorRows.Pass
#print axioms JsProof.Test262.SmGeneratorRows.verified
#print axioms JsProof.Test262.SmGeneratorRows.Pass.replay
