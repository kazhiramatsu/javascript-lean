import Test262RegExpFlagSwap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagSwap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagSwap.lexAll s | none
  let c ← RegExpFlagSwap.parse ts
  return RegExpFlagSwap.check c

theorem switch_exec : checked r#"Object.defineProperty(RegExp.prototype,"unicode",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = some true := by kernel_rfl
theorem global_shadow : checked r#"Object.defineProperty(RegExp.prototype,"global",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = some true := by kernel_rfl
theorem last_flag : checked r#"Object.defineProperty(RegExp.prototype,"sticky",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagSwap.Ordinary.switch_exec
#print axioms JsProof.Test262.RegExpFlagSwap.Ordinary.global_shadow
#print axioms JsProof.Test262.RegExpFlagSwap.Ordinary.last_flag

end JsProof.Test262.RegExpFlagSwap.Ordinary
