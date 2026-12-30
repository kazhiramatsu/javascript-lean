import Test262RegExpExecOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecOrder.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_shadow : admitted r#"var r,res,exec,obj;"# = false := by kernel_rfl
theorem excluded_malformed_comment : admitted r#" * before */ r=/z/;"# = false := by kernel_rfl
theorem excluded_unterminated : admitted r#"/* unclosed"# = false := by kernel_rfl
theorem excluded_poison : admitted r#"obj=r.lastIndex={valueOf:function(){return 0;}};"# = false := by kernel_rfl
theorem excluded_wrong_loop : admitted r#"for(var i=0,sz=indexArray.length;i<sz;i--)"# = false := by kernel_rfl
theorem excluded_bad_override : admitted r#"r.exec=function(){return null;};"# = false := by kernel_rfl
theorem excluded_early : admitted r#"throw
new Error('unsafe');"# = false := by kernel_rfl
theorem excluded_wrong_helper : admitted r#"assert.sameValue(res.index,lastIndex,description+'mismatch');"# = false := by kernel_rfl
theorem excluded_formal : admitted r#"function checkExec(description,regex,input,obj)"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"r.lastIndex=9007199254740992;"# = false := by kernel_rfl
theorem excluded_assign : admitted r#"res=exec('x');"# = false := by kernel_rfl
theorem excluded_mutable : admitted r#"res=r.exec({toString:function(){r.lastIndex=0;return 'a';}});"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_malformed_comment
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_unterminated
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_poison
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_wrong_loop
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_bad_override
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_early
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_wrong_helper
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_unsafe
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_assign
#print axioms JsProof.Test262.RegExpExecOrder.Boundary.excluded_mutable

theorem invalid_comment : clean [] false [.beginComment,.helper 3,.endComment] = none := rfl

#print axioms JsProof.Test262.RegExpExecOrder.Boundary.invalid_comment

end JsProof.Test262.RegExpExecOrder.Boundary
