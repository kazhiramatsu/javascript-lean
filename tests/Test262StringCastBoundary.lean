import Test262StringCast
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCast.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_undeclared : accepted "var v={toString(){n++;throw new Test262Error();}};assert.throws(Test262Error,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var n=0;var v={toString(){n++;throw new Test262Error();}};var n=0;var v={toString(){n++;throw new Test262Error();}};assert.throws(Test262Error,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var v;var Symbol;var n;var out;n=0;v={[Symbol.toPrimitive](){n+=1;return 'qq';},toString(){throw 'unexpected';},valueOf(){throw 'unexpected';}};out=''.replaceAll.call(v,'q','x');assert.sameValue(out,'xx');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_blank : accepted "var n=0;var v={toString(){n++;throw new Test262Error();}};" = false := by kernel_rfl

theorem excluded_wrong : accepted "var v;var n;var out;n=0;v={[Symbol.toPrimitive](){n+=1;return 'qq';},toString(){throw 'unexpected';},valueOf(){throw 'unexpected';}};out=''.replaceAll.call(v,'q','x');assert.sameValue(v,'xx');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_line : accepted "var v;var n;var out;n=0;v={[Symbol.toPrimitive](){n+=1;return\r\n'qq';},toString(){throw 'unexpected';},valueOf(){throw 'unexpected';}};out=''.replaceAll.call(v,'q','x');assert.sameValue(out,'xx');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_line_throw : accepted "var n=0;var v={toString(){n++;throw\nnew Test262Error();}};assert.throws(Test262Error,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_postfix : accepted "var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){n\n++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_question : accepted "var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){n?;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_unseen : accepted "var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){total++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_late : accepted "var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){n++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);if(false){}" = false := by kernel_rfl

theorem excluded_twice : accepted "var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,toString:null,valueOf(){n++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_hook : accepted "var n=0;var x={[Symbol.replace]:undefined,toString:undefined,valueOf(){n++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_missing_semicolon : accepted "var k=0;var u={toString(){k+=1;return 'abc';}};var n=0;var v={toString(){n++;throw new Test262Error();}} var stop={toString(){throw 'early';}};assert.throws(Test262Error,function(){''.replaceAll.call(u,v,stop);});assert.sameValue(n,1);assert.sameValue(k,1);" = false := by kernel_rfl

theorem excluded_wrong_receiver : accepted "var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){n++;return 'A';}};var text=x.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_counter_as_fn : accepted "var n=0;var v={toString(){v++;throw new Test262Error();}};assert.throws(Test262Error,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_named_function : accepted "var total=0;var obj={toString:function total(){total+=1;return 'Q';}};var used='p'.replace('x',obj);assert.sameValue(used,'p');assert.sameValue(total,1);" = false := by kernel_rfl

end JsProof.Test262.StringCast.Boundary

#print axioms JsProof.Test262.StringCast.Boundary.excluded_undeclared
#print axioms JsProof.Test262.StringCast.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringCast.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCast.Boundary.excluded_blank
#print axioms JsProof.Test262.StringCast.Boundary.excluded_wrong
#print axioms JsProof.Test262.StringCast.Boundary.excluded_line
#print axioms JsProof.Test262.StringCast.Boundary.excluded_line_throw
#print axioms JsProof.Test262.StringCast.Boundary.excluded_postfix
#print axioms JsProof.Test262.StringCast.Boundary.excluded_question
#print axioms JsProof.Test262.StringCast.Boundary.excluded_unseen
#print axioms JsProof.Test262.StringCast.Boundary.excluded_late
#print axioms JsProof.Test262.StringCast.Boundary.excluded_twice
#print axioms JsProof.Test262.StringCast.Boundary.excluded_hook
#print axioms JsProof.Test262.StringCast.Boundary.excluded_missing_semicolon
#print axioms JsProof.Test262.StringCast.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.StringCast.Boundary.excluded_counter_as_fn
#print axioms JsProof.Test262.StringCast.Boundary.excluded_named_function
