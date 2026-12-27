import Test262StringBuild
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringBuild.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem concat_list : checked r#"assert.sameValue('A'.concat(1,false,null,-0,'Z'),'A1falsenull0Z');"# = some true := by kernel_rfl

theorem concat_alias : checked r#"var f=String.prototype.concat;assert.sameValue(typeof f,'function');assert.sameValue(f.call(true,'+','x'),'true+x');"# = some true := by kernel_rfl

theorem concat_repeated : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.sameValue('!'.concat(next,next),'!VV');assert.sameValue(n,2);"# = some true := by kernel_rfl

theorem concat_before : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(Test262Error,function(){'!'.concat(next,stop,next);});assert.sameValue(n,2);"# = some true := by kernel_rfl

theorem concat_invalid : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(TypeError,function(){String.prototype.concat.call(null,stop);});assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem concat_wrong : checked r#"assert.sameValue('A'.concat('B','C'),'ACB');"# = some false := by kernel_rfl

theorem concat_after : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(Test262Error,function(){'!'.concat(next,stop,next);});assert.sameValue(n,3);"# = some false := by kernel_rfl

theorem concat_symbol : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(TypeError,function(){'!'.concat(Symbol(),next);});assert.sameValue(n,0);"# = some true := by kernel_rfl

end JsProof.Test262.StringBuild.Controls

#print axioms JsProof.Test262.StringBuild.Controls.concat_list
#print axioms JsProof.Test262.StringBuild.Controls.concat_alias
#print axioms JsProof.Test262.StringBuild.Controls.concat_repeated
#print axioms JsProof.Test262.StringBuild.Controls.concat_before
#print axioms JsProof.Test262.StringBuild.Controls.concat_invalid
#print axioms JsProof.Test262.StringBuild.Controls.concat_wrong
#print axioms JsProof.Test262.StringBuild.Controls.concat_after
#print axioms JsProof.Test262.StringBuild.Controls.concat_symbol
