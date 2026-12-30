import Test262RegExpMatchDepth
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchDepth.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpMatchDepth.lexAll s | return false
  return (RegExpMatchDepth.parse ts).isSome

theorem excluded_hole : admitted r#"assert.deepEqual([[0,1],[0,1],,undefined],"ab".match(/(\w)(\W)?/d).indices);"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/(\w)(\W)?/dg).indices);"# = false := by kernel_rfl
theorem excluded_quantifier : admitted r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/(\w)(\W)*/d).indices);"# = false := by kernel_rfl
theorem excluded_grouped : admitted r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/(\w)(\W)?(a)/d).indices);"# = false := by kernel_rfl
theorem excluded_branch : admitted r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/a|(\w)(\W)?/d).indices);"# = false := by kernel_rfl
theorem excluded_join_name : admitted r#"let join=/(?<tag>.)\k<tag>/du.exec("aa").indices.groups;assert.compareArray([0,1],join.tag);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let d=/(?<tag>.)\k<tag>/du.exec("aa").indices.groups;assert.compareArray([0,1],other.tag);"# = false := by kernel_rfl
theorem excluded_no_index : admitted r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/(\w)(\W)?/).indices);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/(\w)(\W)?/d).indices);t();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_quantifier
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_grouped
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_branch
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_join_name
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_no_index
#print axioms JsProof.Test262.RegExpMatchDepth.Boundary.excluded_tail

end JsProof.Test262.RegExpMatchDepth.Boundary
