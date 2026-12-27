import Test262StringIndexLoop
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIndexLoop.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_past : checked r#"var text=new String('ABC');
for(var idx=0,code=65;code<68;code++,idx++){
  if(text.indexOf(String.fromCharCode(code),idx+1)!==idx){throw new Test262Error('index '+(code-65)+' found '+text.indexOf(String.fromCharCode(code),idx+1));}
}"# = some false := by kernel_rfl

theorem errors_current : checked r#"var text=new String('xy');
for(var idx=0,code=120;code<122;code++,idx++){
  if(text.indexOf(String.fromCharCode(code),idx)!==-1){throw new Test262Error('index '+(code-120)+' found '+text.indexOf(String.fromCharCode(code),idx));}
}"# = some false := by kernel_rfl

theorem errors_start : checked r#"var text=new String('45678');
for(var idx=0,code=52;code<55;code++,idx++){
  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==-1){throw new Test262Error('index '+(code-52)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}
}"# = some false := by kernel_rfl

end JsProof.Test262.StringIndexLoop.Controls

#print axioms JsProof.Test262.StringIndexLoop.Controls.errors_past
#print axioms JsProof.Test262.StringIndexLoop.Controls.errors_current
#print axioms JsProof.Test262.StringIndexLoop.Controls.errors_start
