import Test262RegExpReferences
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReferences.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReferences.lexAll s | none
  let c ← RegExpReferences.parse ts
  return RegExpReferences.check c

theorem wrong_index : checked r#"assert.compareArray(["tt","q"],"tt".match(/\k<n>(?<n>t)\k<n>/u));"# = some false := by kernel_rfl
theorem different : checked r#"assert.compareArray("qp".match(/(.)./),"qp".match(/.(?<x>.)/));"# = some false := by kernel_rfl
theorem read_back : checked r#"let {x,y}="qpq".match(/(?<y>q)(?<x>p)\k<y>/).groups;assert.sameValue(x,"q");assert.sameValue(y,"q");"# = some false := by kernel_rfl
theorem defined : checked r#"assert.sameValue(undefined,/(?<one>r)/.exec("r").groups.one);"# = some false := by kernel_rfl
theorem real_length : checked r#"assert.compareArray({length:"one"},"up".match(/(?<x>.)(?<y>.)/u).groups);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReferences.Wrong.wrong_index
#print axioms JsProof.Test262.RegExpReferences.Wrong.different
#print axioms JsProof.Test262.RegExpReferences.Wrong.read_back
#print axioms JsProof.Test262.RegExpReferences.Wrong.defined
#print axioms JsProof.Test262.RegExpReferences.Wrong.real_length

end JsProof.Test262.RegExpReferences.Wrong
