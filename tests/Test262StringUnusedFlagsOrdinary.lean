import Test262StringUnusedFlags
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringUnusedFlags.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringUnusedFlags.lexAll s | none
  let c ← StringUnusedFlags.parse ts
  return StringUnusedFlags.check c

theorem mixed : checked r#"var id=7;var note="mixed";var got="BaB".match("B","i","g");assert.sameValue(got.index,0);assert.sameValue(got.length,1);assert.sameValue(got[0],"B");got="bb".match("B","i");assert.sameValue(got,null);got="aaA".search("A","i");assert.sameValue(got,2);got="aa".search("A","i");assert.sameValue(got,-1);got="aaa".replace("a","b","g");assert.sameValue(got,"baa");"# = some true := by kernel_rfl
theorem unparsed : checked r#"var n=9;var msg="other";var x="aba".match("b","?");assert.sameValue(x.index,1);"# = some true := by kernel_rfl
theorem once : checked r#"var n=0;var msg="empty";var x="xy".replace("","z","g");assert.sameValue(x,"zxy");"# = some true := by kernel_rfl
theorem sticky : checked r#"var n=2;var msg="start";var x="abb".search("b","y");assert.sameValue(x,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringUnusedFlags.Ordinary.mixed
#print axioms JsProof.Test262.StringUnusedFlags.Ordinary.unparsed
#print axioms JsProof.Test262.StringUnusedFlags.Ordinary.once
#print axioms JsProof.Test262.StringUnusedFlags.Ordinary.sticky

end JsProof.Test262.StringUnusedFlags.Ordinary
