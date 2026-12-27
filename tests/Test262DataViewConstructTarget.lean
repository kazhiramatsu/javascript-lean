import Test262DataViewConstruct
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewConstruct.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem target_own : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), own);"# = some true := by kernel_rfl

theorem target_shared : checked r#"var block = new SharedArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), own);"# = some true := by kernel_rfl

theorem target_default : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = null; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, DataView); assert.sameValue(Object.getPrototypeOf(got), DataView.prototype);"# = some true := by kernel_rfl

theorem target_empty : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = null; var got = Reflect.construct(DataView, [block], Fresh); assert.sameValue(got.constructor, DataView); assert.sameValue(Object.getPrototypeOf(got), DataView.prototype);"# = some true := by kernel_rfl

theorem target_wrong_ctor : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, DataView); assert.sameValue(Object.getPrototypeOf(got), own);"# = some false := by kernel_rfl

theorem target_wrong_object : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), DataView.prototype);"# = some false := by kernel_rfl

theorem target_missing_proto : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = null; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, DataView); assert.sameValue(Object.getPrototypeOf(got), own);"# = some false := by kernel_rfl

theorem target_wrong_ctor_default : checked r#"var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = null; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), DataView.prototype);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConstruct.Controls

#print axioms JsProof.Test262.DataViewConstruct.Controls.target_own
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_shared
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_default
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_empty
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_wrong_ctor
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_wrong_object
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_missing_proto
#print axioms JsProof.Test262.DataViewConstruct.Controls.target_wrong_ctor_default
