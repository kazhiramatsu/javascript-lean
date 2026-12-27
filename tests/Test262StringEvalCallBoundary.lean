import Test262StringEvalCall
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringEvalCall.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem script_0 : accepted "if('blue'.charAt(eval('0;1'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_1 : accepted "if('blue'.charAt(eval('x'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_2 : accepted "if('blue'.charAt(eval('00'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_3 : accepted "if('blue'.charAt(eval('07'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_4 : accepted "if('blue'.charAt(eval('2n'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_5 : accepted "if('blue'.charAt(eval('1e0'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_6 : accepted "if('blue'.charAt(eval('4294967295'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_7 : accepted "if('blue'.charAt(eval('this'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_8 : accepted "if('blue'.charAt(eval('var x=2'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_9 : accepted "if('blue'.charAt(eval('1 + 2'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem script_10 : accepted "if('blue'.charAt(eval('1\\nthrow 2'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem indirect : accepted "if('blue'.charAt((0,eval)('0'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem second : accepted "if('blue'.charAt(eval('0'),eval('1'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem alias : accepted "if('blue'.charAt(evil('0'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem method : accepted "if('blue'.charAt(globalThis.eval('0'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem extra : accepted "if('xyxy'.indexOf('xy',eval(\"\\\"-7\\\"\"))!==0){throw new Test262Error('wrong '+('xyxy'.indexOf('xy',eval(\"\\\"-7\\\"\"))));}extra();" = false := by kernel_rfl

theorem shadow : accepted "function eval(){this.toString=function(){return 'north';};};eval.prototype.charAt=String.prototype.charAt;var cell=new eval;if(cell.charAt(eval('2'),false,null,{})!=='r'){throw new Test262Error('wrong '+(cell.charAt(eval('2'),false,null,{})));}" = false := by kernel_rfl

theorem bad_diag : accepted "if('blue'.charAt(eval('0'))!=='b'){throw new Test262Error('wrong '+other()+('blue'.charAt(eval('0'))));}" = false := by kernel_rfl

theorem eval_diag : accepted "if('blue'.charAt(eval('0'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('f()'))));}" = false := by kernel_rfl

end JsProof.Test262.StringEvalCall.Boundary

#print axioms JsProof.Test262.StringEvalCall.Boundary.script_0
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_1
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_2
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_3
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_4
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_5
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_6
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_7
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_8
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_9
#print axioms JsProof.Test262.StringEvalCall.Boundary.script_10
#print axioms JsProof.Test262.StringEvalCall.Boundary.indirect
#print axioms JsProof.Test262.StringEvalCall.Boundary.second
#print axioms JsProof.Test262.StringEvalCall.Boundary.alias
#print axioms JsProof.Test262.StringEvalCall.Boundary.method
#print axioms JsProof.Test262.StringEvalCall.Boundary.extra
#print axioms JsProof.Test262.StringEvalCall.Boundary.shadow
#print axioms JsProof.Test262.StringEvalCall.Boundary.bad_diag
#print axioms JsProof.Test262.StringEvalCall.Boundary.eval_diag
