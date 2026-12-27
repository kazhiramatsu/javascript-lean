import Test262StringIndexLoop
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIndexLoop.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem not_consecutive : accepted "var text=new String('abcdx');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem offset : accepted "var text=new String('abdc');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem invalid_low : accepted "var text=new String('abcd');\nfor(var idx=0,code=98;code<100;code++,idx++){\n  if(text.indexOf(String.fromCharCode(code),0)!==idx){throw new Test262Error('index '+(code-98)+' found '+text.indexOf(String.fromCharCode(code),0));}\n}" = false := by kernel_rfl

theorem zero_iteration : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<97;code++,idx++){\n  if(text.indexOf(String.fromCharCode(code),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf(String.fromCharCode(code),0));}\n}" = false := by kernel_rfl

theorem overrun : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<100;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem reordered : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;idx++,code++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem postfix_line : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code\n++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem catch_alias : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(idx+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem bad_step : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+4)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem next_two : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),idx+2)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem shadow : accepted "var text=new String('abcd');\nfor(var String=0,code=97;code<99;code++,String++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==String){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem wrong_goal : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==code){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem different_call : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.lastIndexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}" = false := by kernel_rfl

theorem late : accepted "var text=new String('abcd');\nfor(var idx=0,code=97;code<99;code++,idx++){\n  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}\n}f();" = false := by kernel_rfl

end JsProof.Test262.StringIndexLoop.Boundary

#print axioms JsProof.Test262.StringIndexLoop.Boundary.not_consecutive
#print axioms JsProof.Test262.StringIndexLoop.Boundary.offset
#print axioms JsProof.Test262.StringIndexLoop.Boundary.invalid_low
#print axioms JsProof.Test262.StringIndexLoop.Boundary.zero_iteration
#print axioms JsProof.Test262.StringIndexLoop.Boundary.overrun
#print axioms JsProof.Test262.StringIndexLoop.Boundary.reordered
#print axioms JsProof.Test262.StringIndexLoop.Boundary.postfix_line
#print axioms JsProof.Test262.StringIndexLoop.Boundary.catch_alias
#print axioms JsProof.Test262.StringIndexLoop.Boundary.bad_step
#print axioms JsProof.Test262.StringIndexLoop.Boundary.next_two
#print axioms JsProof.Test262.StringIndexLoop.Boundary.shadow
#print axioms JsProof.Test262.StringIndexLoop.Boundary.wrong_goal
#print axioms JsProof.Test262.StringIndexLoop.Boundary.different_call
#print axioms JsProof.Test262.StringIndexLoop.Boundary.late
