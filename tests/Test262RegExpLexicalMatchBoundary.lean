import Test262RegExpLexicalMatch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLexicalMatch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_later : accepted "let r=/x/; let m=r.exec(t); let t=\"x\"; assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_duplicate : accepted "let r=/x/; let r=/a/; let m=r.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_mixed : accepted "let r=/x/; const m=r.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_global : accepted "let RegExp=/x/; let m=RegExp.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_harness : accepted "let assert=/x/; let m=assert.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_undefined : accepted "let undefined=/x/; let m=undefined.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_undeclared : accepted "let r=/x/; let m=other.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_missing : accepted "let r=/x/; let m=r.exec(\"x\"); assert.sameValue(m[0],missing);" = false := by kernel_rfl

theorem excluded_token : accepted "let r=/x/gg; let m=r.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_wrong_method : accepted "let r=/x/; let m=r.test(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_key : accepted "let r=/x/; let m=r.exec(\"x\"); assert.sameValue(m[4294967295],\"x\");" = false := by kernel_rfl

theorem excluded_setter : accepted "let r=/x/; r.lastIndex=0; let m=r.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

theorem excluded_trailing : accepted "let r=/x/; let m=r.exec(\"x\"); assert.sameValue(m[0],\"x\"); pop();" = false := by kernel_rfl

theorem excluded_empty : accepted "const r=/x/; const m=r.exec(\"x\");" = false := by kernel_rfl

theorem excluded_literal : accepted "let r=/(??/; let m=r.exec(\"x\"); assert.sameValue(m[0],\"x\");" = false := by kernel_rfl

end JsProof.Test262.RegExpLexicalMatch.Boundary

#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_later
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_harness
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_undefined
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_undeclared
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_token
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpLexicalMatch.Boundary.excluded_literal
