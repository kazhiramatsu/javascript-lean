import Test262RegExpMeasured
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMeasured.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpMeasured.lexAll s | none
  let c ← RegExpMeasured.parse ts
  return RegExpMeasured.check c

theorem field : checked r#"let kept=/(?<w>m)|(?<w>n)/.exec("n");assert.compareArray(kept,["n",undefined,"n"]);assert.sameValue(kept.groups.w,"m");"# = some false := by kernel_rfl
theorem stale : checked r#"assert.compareArray(/^(?:(?<n>p)|(?<n>q)|z){2}\k<n>$/.exec("pz"),["pz","p",undefined]);"# = some false := by kernel_rfl
theorem missing : checked r#"assert.sameValue(/(\d)\1/.exec("822"),null);"# = some false := by kernel_rfl
theorem split : checked r#"assert.compareArray("\uD83D\uDE00".match(/(.)/u),["\uD83D","\uD83D"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpMeasured.Wrong.field
#print axioms JsProof.Test262.RegExpMeasured.Wrong.stale
#print axioms JsProof.Test262.RegExpMeasured.Wrong.missing
#print axioms JsProof.Test262.RegExpMeasured.Wrong.split

end JsProof.Test262.RegExpMeasured.Wrong
