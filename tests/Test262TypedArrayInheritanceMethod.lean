import Test262TypedArrayInheritance
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayInheritance.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem method_of : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.of,TypedArray.of);assert.sameValue(T.hasOwnProperty("of"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem method_from : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.from,TypedArray.from);assert.sameValue(T.hasOwnProperty("from"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem method_reversed : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.of,TypedArray.from);assert.sameValue(T.hasOwnProperty("of"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem method_order : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.from,TypedArray.of);assert.sameValue(T.hasOwnProperty("from"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem method_keys : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.keys,TypedArray.prototype.values);assert.sameValue(T.prototype.hasOwnProperty("keys"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem method_set : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.set,TypedArray.prototype.set);assert.sameValue(T.prototype.hasOwnProperty("set"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem method_alias : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype[Symbol.iterator],TypedArray.prototype.values);assert.sameValue(T.prototype.hasOwnProperty(Symbol.iterator),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem method_reverse_alias : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.values,TypedArray.prototype[Symbol.iterator]);assert.sameValue(T.prototype.hasOwnProperty("values"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem method_copy : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype[Symbol.iterator],TypedArray.prototype.keys);assert.sameValue(T.prototype.hasOwnProperty(Symbol.iterator),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem method_cross : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.map,TypedArray.from);assert.sameValue(T.prototype.hasOwnProperty("map"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayInheritance.Controls

#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_of
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_from
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_reversed
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_order
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_keys
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_set
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_alias
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_reverse_alias
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_copy
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.method_cross
