import Test262RegExpLexicalMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLexicalMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem reuse_identity : checked r#"const re=/a/g; const copy=re; const a=re.exec("aa"); const b=copy.exec("aa"); assert.sameValue(b.index,1); assert.sameValue(re.lastIndex,2); assert.notSameValue(a,b);"# = some true := by kernel_rfl

theorem reuse_failure : checked r#"let a=/a/y; let first=a.exec("a"); let other=a.exec("a"); assert.sameValue(first.input,"a"); assert.sameValue(other,null); assert.sameValue(a.lastIndex,0);"# = some true := by kernel_rfl

theorem reuse_alias : checked r#"const x=/./; const a=x.exec("k"); const b=a; assert.sameValue(a,b); assert.sameValue(b.length,1);"# = some true := by kernel_rfl

theorem reuse_ctor : checked r#"let x=new RegExp("(ab)","g"); let m=x.exec("xab"); let wanted="ab"; assert.sameValue(m[1],wanted);"# = some true := by kernel_rfl

theorem reuse_number : checked r#"let n=45; let x=/4/; let m=x.exec(n); assert.sameValue(m.input,"45");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLexicalMatch.Controls

#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.reuse_identity
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.reuse_failure
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.reuse_alias
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.reuse_ctor
#print axioms JsProof.Test262.RegExpLexicalMatch.Controls.reuse_number
