import Test262StringHook
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringHook.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem throw_call : checked r#"var p={}; p[Symbol.replace]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){ 'x'.replaceAll(p); });"# = some true := by kernel_rfl

theorem throw_search : checked r#"var p={}; Object.defineProperty(p, Symbol.search, {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.search(p); });"# = some true := by kernel_rfl

theorem throw_get : checked r#"var p={}; Object.defineProperty(p, Symbol.replace, {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.replace(p); });"# = some true := by kernel_rfl

theorem throw_match : checked r#"var p={}; Object.defineProperty(p, Symbol.matchAll, {get(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.matchAll(p); });"# = some true := by kernel_rfl

theorem throw_split : checked r#"var p={}; Object.defineProperty(p, Symbol.split, {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.split(p); });"# = some true := by kernel_rfl

theorem throw_short : checked r#"var p={}; Object.defineProperty(p, Symbol.match, {get(){throw new Test262Error();}});assert.throws(Test262Error,function(){ 'x'.match(p); });"# = some true := by kernel_rfl

end JsProof.Test262.StringHook.Controls

#print axioms JsProof.Test262.StringHook.Controls.throw_call
#print axioms JsProof.Test262.StringHook.Controls.throw_search
#print axioms JsProof.Test262.StringHook.Controls.throw_get
#print axioms JsProof.Test262.StringHook.Controls.throw_match
#print axioms JsProof.Test262.StringHook.Controls.throw_split
#print axioms JsProof.Test262.StringHook.Controls.throw_short
