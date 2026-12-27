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

theorem window_one : checked r#"var text=new String('ABCD');
for(var idx=0,code=0x41;code<0x45;code++,idx++){
  if(text.indexOf(String.fromCharCode(code),0)!==idx){throw new Test262Error('index '+(code-0x41)+' found '+text.indexOf(String.fromCharCode(code),0));}
}"# = some true := by kernel_rfl

theorem window_two : checked r#"var text=new String('abcd');
for(var idx=0,code=97;code<100;code++,idx++){
  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)),idx)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)),idx));}
}"# = some true := by kernel_rfl

theorem window_three : checked r#"var text=new String('abcd');
for(var idx=0,code=97;code<99;code++,idx++){
  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0)!==idx){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),0));}
}"# = some true := by kernel_rfl

theorem window_past : checked r#"var text=new String('abcd');
for(var idx=0,code=97;code<99;code++,idx++){
  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),idx+1)!==-1){throw new Test262Error('index '+(code-97)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)+String.fromCharCode(code+2)),idx+1));}
}"# = some true := by kernel_rfl

theorem window_surrogates : checked r#"var text=new String('\ud7ff\ud800\ud801');
for(var idx=0,code=55295;code<55298;code++,idx++){
  if(text.indexOf(String.fromCharCode(code),0)!==idx){throw new Test262Error('index '+(code-55295)+' found '+text.indexOf(String.fromCharCode(code),0));}
}"# = some true := by kernel_rfl

theorem window_last : checked r#"var text=new String('\ufffe\uffff');
for(var idx=0,code=0xfffe;code<0xffff;code++,idx++){
  if(text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)),0)!==idx){throw new Test262Error('index '+(code-0xfffe)+' found '+text.indexOf((String.fromCharCode(code)+String.fromCharCode(code+1)),0));}
}"# = some true := by kernel_rfl

end JsProof.Test262.StringIndexLoop.Controls

#print axioms JsProof.Test262.StringIndexLoop.Controls.window_one
#print axioms JsProof.Test262.StringIndexLoop.Controls.window_two
#print axioms JsProof.Test262.StringIndexLoop.Controls.window_three
#print axioms JsProof.Test262.StringIndexLoop.Controls.window_past
#print axioms JsProof.Test262.StringIndexLoop.Controls.window_surrogates
#print axioms JsProof.Test262.StringIndexLoop.Controls.window_last
