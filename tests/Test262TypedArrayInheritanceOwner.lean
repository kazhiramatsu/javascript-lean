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

theorem owner_width : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("BYTES_PER_ELEMENT"),true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem owner_width_wrong : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("BYTES_PER_ELEMENT"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem owner_constant : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("BYTES_PER_ELEMENT"),true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem owner_constant_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("BYTES_PER_ELEMENT"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem owner_link : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("prototype"),true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem owner_link_wrong : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("prototype"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem owner_constructor : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("constructor"),true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem owner_constructor_wrong : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("constructor"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem owner_name : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("name"),true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem owner_name_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("name"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem owner_arity : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("length"),true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem owner_arity_wrong : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("length"),false);},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayInheritance.Controls

#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_width
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_width_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_constant
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_constant_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_link
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_link_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_constructor
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_constructor_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_name
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_name_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_arity
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.owner_arity_wrong
