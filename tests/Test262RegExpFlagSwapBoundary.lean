import Test262RegExpFlagSwap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagSwap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFlagSwap.lexAll s | return false
  return (RegExpFlagSwap.parse ts).isSome

theorem excluded_split_arrow : admitted r#"Object.defineProperty(RegExp.prototype,"unicode",{get(){RegExp.prototype.exec=()
=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = false := by kernel_rfl
theorem excluded_rename : admitted r#"Object.defineProperty(RegExp.prototype,"unicode",{get(){RegExp.prototype.test=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"Object.defineProperty(RegExp.prototype,"name",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = false := by kernel_rfl
theorem excluded_bad_return : admitted r#"Object.defineProperty(RegExp.prototype,"unicode",{get(){RegExp.prototype.exec=()=>false;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"Object.defineProperty(RegExp.prototype,"unicode",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var a="kxk";var z=p[Symbol.search](a,"H");assert.sameValue(z,"kxk");"# = false := by kernel_rfl
theorem excluded_lhs : admitted r#"Object.defineProperty(RegExp.prototype,"unicode",{get(){RegExp.prototype.exec=()=>null;}});var p=RegExp("k","g");var p="kxk";var z=p[Symbol.replace](a,"H");assert.sameValue(z,"kxk");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagSwap.Boundary.excluded_split_arrow
#print axioms JsProof.Test262.RegExpFlagSwap.Boundary.excluded_rename
#print axioms JsProof.Test262.RegExpFlagSwap.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpFlagSwap.Boundary.excluded_bad_return
#print axioms JsProof.Test262.RegExpFlagSwap.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.RegExpFlagSwap.Boundary.excluded_lhs

end JsProof.Test262.RegExpFlagSwap.Boundary
