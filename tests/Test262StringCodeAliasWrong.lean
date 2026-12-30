import Test262StringCodeAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeAlias.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeAlias.lexAll s | none
  let c ← StringCodeAlias.parse ts
  return StringCodeAlias.check c

theorem bad_tag : checked r#"if (typeof String.fromCodePoint !== "object") {throw new Test262Error("kind " + typeof String.fromCodePoint);}
if (!(String.hasOwnProperty("fromCodePoint"))) {throw new Test262Error("own " + String.hasOwnProperty("fromCodePoint"));}
if (String.fromCodePoint.length !== 1) {throw new Test262Error("arity " + String.fromCodePoint.length);}
"# = some false := by kernel_rfl
theorem bad_arity : checked r#"if (typeof String.fromCodePoint !== "function") {throw new Test262Error("kind " + typeof String.fromCodePoint);}
if (!(String.hasOwnProperty("fromCodePoint"))) {throw new Test262Error("own " + String.hasOwnProperty("fromCodePoint"));}
if (String.fromCodePoint.length !== 2) {throw new Test262Error("arity " + String.fromCodePoint.length);}
"# = some false := by kernel_rfl
theorem bad_text : checked r#"var __saved__ = String.fromCodePoint;
delete String.fromCodePoint;
if (__saved__(74, 83) !== "SJ") {throw new Test262Error("text " + __saved__(74,83));}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeAlias.Wrong.bad_tag
#print axioms JsProof.Test262.StringCodeAlias.Wrong.bad_arity
#print axioms JsProof.Test262.StringCodeAlias.Wrong.bad_text

end JsProof.Test262.StringCodeAlias.Wrong
