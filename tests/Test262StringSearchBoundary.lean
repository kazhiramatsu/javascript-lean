import Test262StringSearch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSearch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem overlong : accepted "assert.sameValue(\"\".lastIndexOf(\"a\"),-1);" = false := by kernel_rfl

theorem overlong_position : accepted "assert.sameValue(\"ab\".lastIndexOf(\"abc\",1),-1);" = false := by kernel_rfl

theorem unbounded : accepted "var x=\"abc\";assert.sameValue(x.lastIndexOf(\"a\"),0);" = false := by kernel_rfl

theorem dynamic : accepted "assert.sameValue(\"abc\".lastIndexOf({toString(){return \"a\";}}),0);" = false := by kernel_rfl

theorem shadow : accepted "let Symbol=\"a\";assert(\"abc\".includes(Symbol));" = false := by kernel_rfl

theorem length_alias : accepted "assert(\"a\".startsWith(\"a\",missing.length));" = false := by kernel_rfl

theorem length_effects : accepted "var q=\"x\";assert(q.startsWith(\"x\",q.length++));" = false := by kernel_rfl

theorem not_exact : accepted "var q=\"x\";assert(q.startsWith(\"x\",q.length-9007199254740993));" = false := by kernel_rfl

theorem non_symbol : accepted "assert(\"a\".startsWith({match:true}));" = false := by kernel_rfl

theorem unsupported : accepted "assert(\"a\".startsWith(/a/));" = false := by kernel_rfl

theorem method_trailing : accepted "var q={toString(){return \"x\";danger();}};assert(\"x\".endsWith(q));" = false := by kernel_rfl

theorem program_trailing : accepted "assert(\"a\".endsWith(\"a\"));Object.preventExtensions(String.prototype);" = false := by kernel_rfl

end JsProof.Test262.StringSearch.Boundary

#print axioms JsProof.Test262.StringSearch.Boundary.overlong
#print axioms JsProof.Test262.StringSearch.Boundary.overlong_position
#print axioms JsProof.Test262.StringSearch.Boundary.unbounded
#print axioms JsProof.Test262.StringSearch.Boundary.dynamic
#print axioms JsProof.Test262.StringSearch.Boundary.shadow
#print axioms JsProof.Test262.StringSearch.Boundary.length_alias
#print axioms JsProof.Test262.StringSearch.Boundary.length_effects
#print axioms JsProof.Test262.StringSearch.Boundary.not_exact
#print axioms JsProof.Test262.StringSearch.Boundary.non_symbol
#print axioms JsProof.Test262.StringSearch.Boundary.unsupported
#print axioms JsProof.Test262.StringSearch.Boundary.method_trailing
#print axioms JsProof.Test262.StringSearch.Boundary.program_trailing
