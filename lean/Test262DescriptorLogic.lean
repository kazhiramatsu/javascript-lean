import Test262DescriptorExpressionLaws

/-! Logical AND preserves all effects of its left operand. Only a normal
truthy value triggers the second evaluation, in that intermediate heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DescriptorScripts
open Objects

variable {h t : Store} {a b : Expr} {x : V}

theorem and_falsy (left : eval h a = some (.normal x,t))
    (cond : Properties.truthy x = false) :
    eval h (.logicalAnd a b) = some (.normal x,t) := by
  rw [eval,left]
  change (if Properties.truthy x then eval t b else some (.normal x,t)) = _
  rw [cond]
  rfl

theorem and_truthy (left : eval h a = some (.normal x,t))
    (cond : Properties.truthy x = true) :
    eval h (.logicalAnd a b) = eval t b := by
  rw [eval,left]
  change (if Properties.truthy x then eval t b else some (.normal x,t)) = _
  rw [cond]
  rfl

theorem and_throw (left : eval h a = some (.throwValue x,t)) :
    eval h (.logicalAnd a b) = some (.throwValue x,t) := by
  rw [eval,left]
  rfl

theorem and_typeError (left : eval h a = some (.typeError,t)) :
    eval h (.logicalAnd a b) = some (.typeError,t) := by
  rw [eval,left]
  rfl

end JsProof.Test262.DescriptorScripts
