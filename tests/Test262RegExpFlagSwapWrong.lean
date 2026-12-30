import Test262RegExpFlagSwap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagSwap.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagSwap.lexAll s | none
  let c ← RegExpFlagSwap.parse ts
  return RegExpFlagSwap.check c

theorem old_builtin : checked r#"Object.defineProperty(RegExp.prototype,"dotAll",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"HxH");"# = some false := by kernel_rfl
theorem one_match : checked r#"Object.defineProperty(RegExp.prototype,"global",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"Hxk");"# = some false := by kernel_rfl
theorem lost_subject : checked r#"Object.defineProperty(RegExp.prototype,"unicodeSets",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagSwap.Wrong.old_builtin
#print axioms JsProof.Test262.RegExpFlagSwap.Wrong.one_match
#print axioms JsProof.Test262.RegExpFlagSwap.Wrong.lost_subject

end JsProof.Test262.RegExpFlagSwap.Wrong
