import Test262StringMatcher
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMatcher.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem save_actual : checked r#"var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);"# = some true := by kernel_rfl

theorem save_value : checked r#"var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],'not input');"# = some false := by kernel_rfl

theorem save_count : checked r#"var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,2);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);"# = some false := by kernel_rfl

theorem save_replace : checked r#"var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.replace]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.replaceAll(rx,'b'),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,2);assert.sameValue(argv[0],input);assert.sameValue(argv[1],'b');"# = some true := by kernel_rfl

end JsProof.Test262.StringMatcher.Controls

#print axioms JsProof.Test262.StringMatcher.Controls.save_actual
#print axioms JsProof.Test262.StringMatcher.Controls.save_value
#print axioms JsProof.Test262.StringMatcher.Controls.save_count
#print axioms JsProof.Test262.StringMatcher.Controls.save_replace
