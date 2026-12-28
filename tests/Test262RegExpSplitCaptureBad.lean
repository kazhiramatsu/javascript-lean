import Test262RegExpSplitCapture
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSplitCapture.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_reused : checked r#"var picked;var rx={};rx.constructor=function(){};rx.constructor[Symbol.species]=function(_,tag){picked=tag;return /q/y;};rx.flags='gy';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'gy');rx.flags='qY';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'gy');rx.flags='y?';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'y?');"# = some false := by kernel_rfl

theorem bad_arity : checked r#"var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=arguments;return /_/y;};pieces=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof rx.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[0],rx);assert.sameValue(argv[1],'giy');"# = some false := by kernel_rfl

theorem bad_flags : checked r#"var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=arguments;return /_/y;};pieces=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof rx.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[0],rx);assert.sameValue(argv[1],'y');"# = some false := by kernel_rfl

theorem bad_literal : checked r#"var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=arguments;return /q/y;};pieces=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof rx.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[0],rx);assert.sameValue(argv[1],'giy');"# = some false := by kernel_rfl

theorem bad_convert : checked r#"var rx={constructor:function(){},flags:{toString:function(){return 'xy z';}}};var picked;rx.constructor=function(){};rx.constructor[Symbol.species]=function(_,tag){picked=tag;return /q/y;};RegExp.prototype[Symbol.split].call(rx);assert.sameValue(picked,'xy zy');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSplitCapture.Controls

#print axioms JsProof.Test262.RegExpSplitCapture.Controls.bad_reused
#print axioms JsProof.Test262.RegExpSplitCapture.Controls.bad_arity
#print axioms JsProof.Test262.RegExpSplitCapture.Controls.bad_flags
#print axioms JsProof.Test262.RegExpSplitCapture.Controls.bad_literal
#print axioms JsProof.Test262.RegExpSplitCapture.Controls.bad_convert
