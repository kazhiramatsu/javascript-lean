import Test262BigIntConversion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BigIntConversion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "let BigInt='1';assert.sameValue(BigInt('42'),42n);" = false := by kernel_rfl

theorem line : accepted "let o={valueOf:function(){return/*\r\n*/'42';}};assert.sameValue(BigInt(o),42n);" = false := by kernel_rfl

theorem early : accepted "assert.sameValue(BigInt(s),1n);let s='1';" = false := by kernel_rfl

theorem constant : accepted "const s='1';s='2';assert.sameValue(BigInt(s),2n);" = false := by kernel_rfl

theorem double : accepted "let s='1';let t='2';assert.sameValue(BigInt(s),1n);" = false := by kernel_rfl

theorem duplicate : accepted "assert.sameValue(BigInt({valueOf:function(){return 1;},valueOf:function(){return 2;}}),2n);" = false := by kernel_rfl

theorem computed : accepted "assert.sameValue(BigInt({[Symbol.iterator]:function(){return 1;}}),1n);" = false := by kernel_rfl

theorem throw_line : accepted "assert.throws(Test262Error,function(){BigInt({valueOf:function(){throw\nnew Test262Error();}});});" = false := by kernel_rfl

theorem shadow_hook : accepted "let arguments=true;let token={[Symbol.toPrimitive]:function(){if(init){init=false;return '077';}throw new Test262Error('late');},valueOf:function(){return 2;}};assert.sameValue(BigInt(token),77n);" = false := by kernel_rfl

theorem unknown : accepted "let init=true;let token={[Symbol.toPrimitive]:function(){if(init){base=false;return '077';}throw new Test262Error('late');},valueOf:function(){return 2;}};assert.sameValue(BigInt(token),77n);" = false := by kernel_rfl

theorem missing_binding : accepted "var obj={valueOf:function(){count++;return 0.5;}};assert.throws(RangeError,function(){BigInt(obj);});" = false := by kernel_rfl

theorem empty : accepted "assert.sameValue(BigInt({}),0n);" = false := by kernel_rfl

theorem large_number : accepted "assert.sameValue(BigInt(100000000000000000002),100000000000000000000n);" = false := by kernel_rfl

theorem dot_space : accepted "assert.throws(RangeError,function(){BigInt(. 1);});" = false := by kernel_rfl

theorem dot_comment : accepted "assert.throws(RangeError,function(){BigInt(./**/1);});" = false := by kernel_rfl

theorem separator : accepted "assert.sameValue(BigInt(1_2),12n);" = false := by kernel_rfl

theorem shadow_loop : accepted "let s='0B1';for(let s=0;s<65;s++)s+='0';assert.sameValue(BigInt('42'),42n);" = false := by kernel_rfl

theorem step_line : accepted "let s='0B1';for(let i=0;i<65;i\n++)s+='0';assert.sameValue(BigInt('42'),42n);" = false := by kernel_rfl

theorem wrong_counter : accepted "let s='0B1';for(let i=0;i<65;j++)s+='0';assert.sameValue(BigInt('42'),42n);" = false := by kernel_rfl

theorem split_append : accepted "let s='0B1';for(let i=0;i<65;i++)s+ ='0';assert.sameValue(BigInt('42'),42n);" = false := by kernel_rfl

theorem bad_assumption : accepted "let env='1';" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue(BigInt('42'),42n);side();" = false := by kernel_rfl

theorem mutated_call : accepted "BigInt=other;assert.sameValue(BigInt('42'),42n);" = false := by kernel_rfl

theorem unreachable : accepted "assert.sameValue(BigInt('42'),42n);assert.throws(SyntaxError,function(){BigInt('1n');other();});" = false := by kernel_rfl

end JsProof.Test262.BigIntConversion.Boundary

#print axioms JsProof.Test262.BigIntConversion.Boundary.shadow
#print axioms JsProof.Test262.BigIntConversion.Boundary.line
#print axioms JsProof.Test262.BigIntConversion.Boundary.early
#print axioms JsProof.Test262.BigIntConversion.Boundary.constant
#print axioms JsProof.Test262.BigIntConversion.Boundary.double
#print axioms JsProof.Test262.BigIntConversion.Boundary.duplicate
#print axioms JsProof.Test262.BigIntConversion.Boundary.computed
#print axioms JsProof.Test262.BigIntConversion.Boundary.throw_line
#print axioms JsProof.Test262.BigIntConversion.Boundary.shadow_hook
#print axioms JsProof.Test262.BigIntConversion.Boundary.unknown
#print axioms JsProof.Test262.BigIntConversion.Boundary.missing_binding
#print axioms JsProof.Test262.BigIntConversion.Boundary.empty
#print axioms JsProof.Test262.BigIntConversion.Boundary.large_number
#print axioms JsProof.Test262.BigIntConversion.Boundary.dot_space
#print axioms JsProof.Test262.BigIntConversion.Boundary.dot_comment
#print axioms JsProof.Test262.BigIntConversion.Boundary.separator
#print axioms JsProof.Test262.BigIntConversion.Boundary.shadow_loop
#print axioms JsProof.Test262.BigIntConversion.Boundary.step_line
#print axioms JsProof.Test262.BigIntConversion.Boundary.wrong_counter
#print axioms JsProof.Test262.BigIntConversion.Boundary.split_append
#print axioms JsProof.Test262.BigIntConversion.Boundary.bad_assumption
#print axioms JsProof.Test262.BigIntConversion.Boundary.tail
#print axioms JsProof.Test262.BigIntConversion.Boundary.mutated_call
#print axioms JsProof.Test262.BigIntConversion.Boundary.unreachable
