import Test262StringSearch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSearch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effects_receiver : checked r#"var x=0;var q={toString(){x++;throw new Test262Error();}};assert.throws(TypeError,()=>{String.prototype.includes.call(null,q);});assert.sameValue(x,0);"# = some true := by kernel_rfl

theorem effects_guard : checked r#"var x=0;var q={toString(){x++;return "x";},[Symbol.match]:true};assert.throws(TypeError,()=>{"x".startsWith(q);});assert.sameValue(x,0);"# = some true := by kernel_rfl

theorem effects_bypass : checked r#"var q={toString(){return "x";},[Symbol.match]:true};assert.sameValue("axb".indexOf(q),1);"# = some true := by kernel_rfl

theorem effects_bypass_wrong : checked r#"var q={toString(){return "x";},[Symbol.match]:true};assert.throws(TypeError,()=>{"x".indexOf(q);});"# = some false := by kernel_rfl

theorem effects_falsy : checked r#"var q={toString(){return "x";},[Symbol.match]:null};assert("x".endsWith(q));"# = some true := by kernel_rfl

theorem effects_empty : checked r#"var n=0;var p={valueOf(){n++;throw new Test262Error();}};assert.throws(Test262Error,()=>{"abc".includes("",p);});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem effects_error : checked r#"assert.throws(TypeError,()=>{"abc".indexOf(Object(Symbol("x")));}); assert.throws(TypeError,()=>{"".indexOf("",Object(0n));});"# = some true := by kernel_rfl

theorem effects_order : checked r#"let n=0;let p={valueOf(){n++;return 1;}};assert.throws(TypeError,()=>{"".includes(Symbol(),p);});assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem effects_wrong_count : checked r#"let n=0;let p={valueOf(){n++;return 1;}};assert.throws(TypeError,()=>{"".includes(Symbol(),p);});assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem effects_fallback : checked r#"let q={toString:null,valueOf(){return "a";}};assert("abc".startsWith(q));"# = some true := by kernel_rfl

theorem effects_hint : checked r#"let q={toString(){throw new Test262Error();},[Symbol.toPrimitive](){return "b";}};assert.sameValue("abc".indexOf(q),1);"# = some true := by kernel_rfl

end JsProof.Test262.StringSearch.Controls

#print axioms JsProof.Test262.StringSearch.Controls.effects_receiver
#print axioms JsProof.Test262.StringSearch.Controls.effects_guard
#print axioms JsProof.Test262.StringSearch.Controls.effects_bypass
#print axioms JsProof.Test262.StringSearch.Controls.effects_bypass_wrong
#print axioms JsProof.Test262.StringSearch.Controls.effects_falsy
#print axioms JsProof.Test262.StringSearch.Controls.effects_empty
#print axioms JsProof.Test262.StringSearch.Controls.effects_error
#print axioms JsProof.Test262.StringSearch.Controls.effects_order
#print axioms JsProof.Test262.StringSearch.Controls.effects_wrong_count
#print axioms JsProof.Test262.StringSearch.Controls.effects_fallback
#print axioms JsProof.Test262.StringSearch.Controls.effects_hint
