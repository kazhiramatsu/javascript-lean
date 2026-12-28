import Test262RegExpSplitCapture
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitCapture.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_brand : accepted "var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=arguments;return /_/y;};pieces=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof argv.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[0],rx);assert.sameValue(argv[1],'giy');" = false := by kernel_rfl

theorem excluded_binding : accepted "var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=this;return /_/y;};pieces=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof rx.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[0],rx);assert.sameValue(argv[1],'giy');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var picked;var rx={};rx.constructor=function(){};rx.constructor[Symbol.species]=function(_,picked){picked=picked;return /q/y;};rx.flags='gy';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'gy');rx.flags='qY';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'qYy');rx.flags='y?';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'y?');" = false := by kernel_rfl

theorem excluded_reserved : accepted "var picked;var RegExp={};RegExp.constructor=function(){};RegExp.constructor[Symbol.species]=function(_,tag){picked=tag;return /q/y;};RegExp.flags='gy';RegExp.prototype[Symbol.split].call(RegExp,'');assert.sameValue(picked,'gy');RegExp.flags='qY';RegExp.prototype[Symbol.split].call(RegExp,'');assert.sameValue(picked,'qYy');RegExp.flags='y?';RegExp.prototype[Symbol.split].call(RegExp,'');assert.sameValue(picked,'y?');" = false := by kernel_rfl

theorem excluded_index : accepted "var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=arguments;return /_/y;};pieces=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof rx.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[2],rx);assert.sameValue(argv[1],'giy');" = false := by kernel_rfl

theorem excluded_arrow : accepted "var picked;var rx={};rx.constructor=function(){};rx.constructor[Symbol.species]=(_,tag)=>{picked=tag;return /q/y;};rx.flags='gy';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'gy');rx.flags='qY';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'qYy');rx.flags='y?';RegExp.prototype[Symbol.split].call(rx,'');assert.sameValue(picked,'y?');" = false := by kernel_rfl

theorem excluded_missing : accepted "var picked;var rx={};rx.constructor=function(){};rx.constructor[Symbol.species]=function(_,tag){picked=tag;return /q/y;};" = false := by kernel_rfl

theorem excluded_piece : accepted "var self,argv,pieces;var rx=/not/gi;rx.constructor=function(){};rx.constructor[Symbol.species]=function(){self=this;argv=arguments;return /_/y;};self=RegExp.prototype[Symbol.split].call(rx,'x_y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert(self instanceof rx.constructor[Symbol.species]);assert.sameValue(argv.length,2);assert.sameValue(argv[0],rx);assert.sameValue(argv[1],'giy');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var rx={constructor:function(){},flags:{toString:function(){return 'xy z';}}};var picked;rx.constructor=function(){};rx.constructor[Symbol.species]=function(_,tag){picked=tag;return /q/y;};RegExp.prototype[Symbol.split].call(rx);assert.sameValue(picked,'xy z');false;" = false := by kernel_rfl

end JsProof.Test262.RegExpSplitCapture.Boundary

#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_brand
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_arrow
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_piece
#print axioms JsProof.Test262.RegExpSplitCapture.Boundary.excluded_trailing
