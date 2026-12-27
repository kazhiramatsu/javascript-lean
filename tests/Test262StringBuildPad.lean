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

theorem pad_default : checked r#"assert.sameValue('A'.padStart(4,undefined),'   A');"# = some true := by kernel_rfl

theorem pad_trunc : checked r#"assert.sameValue('X'.padEnd(5,'abc'),'Xabca');"# = some true := by kernel_rfl

theorem pad_surrogate : checked r#"assert.sameValue("X".padStart(4,"\uD83D\uDE80"),"\uD83D\uDE80\uD83DX");"# = some true := by kernel_rfl

theorem pad_short : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.sameValue('AB'.padEnd(2,stop),'AB');assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem pad_empty : checked r#"assert.sameValue('AB'.padStart(Infinity,''),'AB');"# = some true := by kernel_rfl

theorem pad_conversion : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(Test262Error,function(){'X'.padStart(3,stop);});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem pad_order : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(Test262Error,function(){'X'.padStart(stop,next);});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem pad_wrong : checked r#"assert.sameValue('X'.padEnd(3,'ab'),'abX');"# = some false := by kernel_rfl

theorem pad_early : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.sameValue('AB'.padStart(0,stop),'AB');assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem pad_null : checked r#"assert.sameValue('X'.padEnd(4,null),'X   ');"# = some false := by kernel_rfl

end JsProof.Test262.StringBuild.Controls

#print axioms JsProof.Test262.StringBuild.Controls.pad_default
#print axioms JsProof.Test262.StringBuild.Controls.pad_trunc
#print axioms JsProof.Test262.StringBuild.Controls.pad_surrogate
#print axioms JsProof.Test262.StringBuild.Controls.pad_short
#print axioms JsProof.Test262.StringBuild.Controls.pad_empty
#print axioms JsProof.Test262.StringBuild.Controls.pad_conversion
#print axioms JsProof.Test262.StringBuild.Controls.pad_order
#print axioms JsProof.Test262.StringBuild.Controls.pad_wrong
#print axioms JsProof.Test262.StringBuild.Controls.pad_early
#print axioms JsProof.Test262.StringBuild.Controls.pad_null
