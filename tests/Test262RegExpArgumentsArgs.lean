import Test262RegExpArguments
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpArguments.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem args_group : checked r#"var observed;var transform=function(){observed=arguments;};/m(.)(q)?(.)/[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,6);assert.sameValue(observed[0],'mxy');assert.sameValue(observed[1],'x');assert.sameValue(observed[2],undefined);assert.sameValue(observed[3],'y');assert.sameValue(observed[4],1);assert.sameValue(observed[5],'pmxy');"# = some true := by kernel_rfl

theorem args_again : checked r#"var observed;var transform=function(){observed=arguments;};/(x)/g[Symbol.replace]('xxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,4);assert.sameValue(observed[0],'x');assert.sameValue(observed[1],'x');assert.sameValue(observed[2],1);assert.sameValue(observed[3],'xxy');"# = some true := by kernel_rfl

theorem args_array : checked r#"var observed;var transform=function(){observed=arguments;};var rx=/x/;rx.exec=function(){return [];};rx[Symbol.replace]('pmxy',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,3);assert.sameValue(observed[0],'undefined');assert.sameValue(observed[1],0);assert.sameValue(observed[2],'pmxy');"# = some true := by kernel_rfl

theorem args_utf16 : checked r#"var observed;var transform=function(){observed=arguments;};/A/[Symbol.replace]('\uD83D\uDE03A',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,3);assert.sameValue(observed[0],'A');assert.sameValue(observed[1],2);assert.sameValue(observed[2],'\uD83D\uDE03A');"# = some true := by kernel_rfl

theorem args_extra : checked r#"var observed;var transform=function(){observed=arguments;};/(y)/[Symbol.replace]('py',transform);assert.notSameValue(observed,undefined);assert.sameValue(observed.length,4);assert.sameValue(observed[0],'y');assert.sameValue(observed[1],'y');assert.sameValue(observed[2],1);assert.sameValue(observed[3],'py');assert.sameValue(observed[4],undefined);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpArguments.Controls

#print axioms JsProof.Test262.RegExpArguments.Controls.args_group
#print axioms JsProof.Test262.RegExpArguments.Controls.args_again
#print axioms JsProof.Test262.RegExpArguments.Controls.args_array
#print axioms JsProof.Test262.RegExpArguments.Controls.args_utf16
#print axioms JsProof.Test262.RegExpArguments.Controls.args_extra
