import Test262StringPosition
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPosition.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_alias : checked r#"const f = String.prototype.charAt; assert.sameValue(typeof f, "function"); assert.throws(TypeError, function(){ f.call(null); });"# = some true := by kernel_rfl

theorem errors_symbol : checked r#"assert.throws(TypeError, () => { "abc".slice(0, Symbol()); }); assert.throws(TypeError, () => { "abc".at(1n); });"# = some true := by kernel_rfl

theorem errors_none : checked r#"assert.throws(TypeError, () => { "abc".charAt(Object.create(null)); });"# = some true := by kernel_rfl

theorem errors_exotic : checked r#"let n = 0; let p = { [Symbol.toPrimitive]() { n++; return 1; }, valueOf() { throw new Test262Error(); } }; assert.sameValue("abc".at(p), "b"); assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem errors_fallback : checked r#"var p={valueOf(){return {};}, toString(){return "2";}}; assert.sameValue("abc".at(p),"c");"# = some true := by kernel_rfl

theorem errors_receiver : checked r#"let n = 0; let p = {valueOf(){n++;return 1;}}; assert.throws(TypeError,()=>{String.prototype.slice.call(null,p,p);}); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem errors_cut : checked r#"let n=0; let p={valueOf(){n++;throw new Test262Error();}}; assert.throws(Test262Error,()=>{"abc".slice(p,p);}); assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem errors_end : checked r#"let n=0; let p={valueOf(){n++;return 1;}}; let q={valueOf(){n++;throw new Test262Error();}}; assert.throws(Test262Error,()=>{"".slice(p,q);}); assert.sameValue(n,2);"# = some true := by kernel_rfl

theorem errors_wrong_count : checked r#"let n=0; let p={valueOf(){n++;throw new Test262Error();}}; assert.throws(Test262Error,()=>{"abc".slice(p,p);}); assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem errors_wrong_kind : checked r#"assert.throws(TypeError,()=>{"abc".charAt({valueOf(){throw new Test262Error();}});});"# = some false := by kernel_rfl

theorem errors_wrong_order : checked r#"assert.throws(Test262Error,()=>{String.prototype.slice.call(Symbol(),{valueOf(){throw new Test262Error();}});});"# = some false := by kernel_rfl

end JsProof.Test262.StringPosition.Controls

#print axioms JsProof.Test262.StringPosition.Controls.errors_alias
#print axioms JsProof.Test262.StringPosition.Controls.errors_symbol
#print axioms JsProof.Test262.StringPosition.Controls.errors_none
#print axioms JsProof.Test262.StringPosition.Controls.errors_exotic
#print axioms JsProof.Test262.StringPosition.Controls.errors_fallback
#print axioms JsProof.Test262.StringPosition.Controls.errors_receiver
#print axioms JsProof.Test262.StringPosition.Controls.errors_cut
#print axioms JsProof.Test262.StringPosition.Controls.errors_end
#print axioms JsProof.Test262.StringPosition.Controls.errors_wrong_count
#print axioms JsProof.Test262.StringPosition.Controls.errors_wrong_kind
#print axioms JsProof.Test262.StringPosition.Controls.errors_wrong_order
