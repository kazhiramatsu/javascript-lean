import Test262RegExpReferences
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReferences.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpReferences.lexAll s | return false
  return (RegExpReferences.parse ts).isSome

theorem excluded_reserved : admitted r#"let {undefined}="q".match(/(?<undefined>q)/).groups;assert.sameValue(undefined,"q");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"let {x,x}="p".match(/(?<x>p)/).groups;assert.sameValue(x,"p");assert.sameValue(x,"p");"# = false := by kernel_rfl
theorem excluded_prototype_key : admitted r#"assert.compareArray({__proto__:"p"},"p".match(/(?<x>p)/).groups);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"let {x}="q".match(/(?<x>q)/).groups;assert.sameValue(y,"q");"# = false := by kernel_rfl
theorem excluded_cross_row : admitted r#"let {x,y}="qpq".match(/(?<y>q)(?<x>p)\k<y>/u).groups;assert.sameValue(x,"p");assert.sameValue(y,"q");let {x,y}="qpq".match(/(?<y>q)(?<x>p)\k<y>/u).groups;assert.sameValue(x,"p");assert.sameValue(y,"q");"# = false := by kernel_rfl
theorem excluded_member : admitted r#"assert.compareArray({a:"p"},"q".match(/(?<a>q)/).other);"# = false := by kernel_rfl
theorem excluded_qualified : admitted r#"assert.sameValue("p",/p/.exec("p").index);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(null,"p".match(/q/));boom();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_prototype_key
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_cross_row
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_member
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_qualified
#print axioms JsProof.Test262.RegExpReferences.Boundary.excluded_trailing

end JsProof.Test262.RegExpReferences.Boundary
