import Test262RegExpRelation
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRelation.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_plain_false : accepted "var item={constructor:RegExp};item[Symbol.match]=false;assert.sameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_setter : accepted "var item={set constructor(x){}};item[Symbol.match]=[];assert.sameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var item={constructor:null,constructor:RegExp};item[Symbol.match]=[];assert.sameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_new : accepted "var item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(new RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_flags : accepted "var item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(RegExp(item,'g'),item,\"identity\");" = false := by kernel_rfl

theorem excluded_other_symbol : accepted "var item=/(?:)/;item[Symbol.matchAll]=false;assert.notSameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Symbol=/(?:)/;Symbol[Symbol.match]=false;assert.notSameValue(RegExp(Symbol),Symbol,\"identity\");" = false := by kernel_rfl

theorem excluded_rhs : accepted "var item=/(?:)/;item[Symbol.match]=compute();assert.notSameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_unknown : accepted "var item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(RegExp(unknown),item,\"identity\");" = false := by kernel_rfl

theorem excluded_identity : accepted "var item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(RegExp(item),other,\"identity\");" = false := by kernel_rfl

theorem excluded_undeclared : accepted "item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_trailing : accepted "var item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(RegExp(item),item,\"identity\");item.constructor=null;" = false := by kernel_rfl

theorem excluded_same_line : accepted "var item=/(?:)/;item[Symbol.match]=Symbol() assert.notSameValue(RegExp(item),item,\"identity\");" = false := by kernel_rfl

theorem excluded_empty : accepted "var item=/(?:)/;" = false := by kernel_rfl

end JsProof.Test262.RegExpRelation.Boundary

#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_plain_false
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_new
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_other_symbol
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_rhs
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_identity
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_undeclared
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_same_line
#print axioms JsProof.Test262.RegExpRelation.Boundary.excluded_empty
