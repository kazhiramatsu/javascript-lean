import Test262StringCodeAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeAlias.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeAlias.lexAll s | none
  let c ← StringCodeAlias.parse ts
  return StringCodeAlias.check c

theorem alias : checked r#"var __saved__ = String.fromCodePoint;
delete String.fromCodePoint;
if (__saved__(74, 83) !== "JS") {throw new Test262Error("text " + __saved__(74,83));}
"# = some true := by kernel_rfl
theorem shape : checked r#"if (typeof String.fromCodePoint !== "function") {throw new Test262Error("kind " + typeof String.fromCodePoint);}
if (!(String.hasOwnProperty("fromCodePoint"))) {throw new Test262Error("own " + String.hasOwnProperty("fromCodePoint"));}
if (String.fromCodePoint.length !== 1) {throw new Test262Error("arity " + String.fromCodePoint.length);}
"# = some true := by kernel_rfl
theorem noConversion : checked r#"var __saved__ = String.fromCodePoint;
delete String.fromCodePoint;
try { var __ret = new __saved__({valueOf(){throw new Test262Error();}}); throw new Test262Error("new worked"); }
catch (err) { if (err instanceof Test262Error) throw err; }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCodeAlias.Ordinary.alias
#print axioms JsProof.Test262.StringCodeAlias.Ordinary.shape
#print axioms JsProof.Test262.StringCodeAlias.Ordinary.noConversion

end JsProof.Test262.StringCodeAlias.Ordinary
