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

theorem hidden_buffer : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("buffer"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_buffer_wrong : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("buffer"),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_count : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("length"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_count_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("length"),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_offset : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("byteOffset"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_offset_wrong : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("byteOffset"),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_iterator : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(Symbol.iterator),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_iterator_wrong : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(Symbol.iterator),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_tag : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(Symbol.toStringTag),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_tag_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty(Symbol.toStringTag),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_species : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty(Symbol.species),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_species_wrong : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty(Symbol.species),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_set : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("set"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_set_wrong : checked r#"testWithTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("set"),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_of : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("of"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_of_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(T){assert.sameValue(T.hasOwnProperty("of"),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem hidden_sort : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("sort"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem hidden_sort_wrong : checked r#"testWithAllTypedArrayConstructors(function(T){assert.sameValue(T.prototype.hasOwnProperty("sort"),true);},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayInheritance.Controls

#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_buffer
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_buffer_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_count
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_count_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_offset
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_offset_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_iterator
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_iterator_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_tag
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_tag_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_species
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_species_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_set
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_set_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_of
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_of_wrong
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_sort
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.hidden_sort_wrong
