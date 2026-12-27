import Test262TypedArrayOrdinary
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayOrdinary.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem symbol_same_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[t], undefined); });"# = some true := by kernel_rfl

theorem symbol_same_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[t], 2); });"# = some false := by kernel_rfl

theorem symbol_get_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[s], 2); });"# = some true := by kernel_rfl

theorem symbol_get_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[s], undefined); });"# = some false := by kernel_rfl

theorem symbol_literal_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let k = Symbol("0"); a[k] = 42; assert.sameValue(a[k], 42); });"# = some true := by kernel_rfl

theorem symbol_literal_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let k = Symbol("0"); a[k] = 42; assert.sameValue(a[k], 0); });"# = some false := by kernel_rfl

theorem symbol_inherit_ok : checked r#"var g = Symbol("same"); TypedArray.prototype[g] = "global"; testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[g], "global"); });"# = some true := by kernel_rfl

theorem symbol_inherit_bad : checked r#"var g = Symbol("same"); TypedArray.prototype[g] = "global"; testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[g], 2); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Controls

#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_same_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_same_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_get_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_get_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_literal_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_literal_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_inherit_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.symbol_inherit_bad
