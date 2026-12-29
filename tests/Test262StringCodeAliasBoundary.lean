import Test262StringCodeAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeAlias.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringCodeAlias.lexAll s | return false
  return (StringCodeAlias.parse ts).isSome

theorem excluded_wrong_delete : admitted r#"var __saved__ = String.fromCodePoint;
delete String.fromCharCode;
if (__saved__(74, 83) !== "JS") {throw new Test262Error("text " + __saved__(74,83));}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String = String.fromCodePoint;
delete String.fromCodePoint;
if (String(74, 83) !== "JS") {throw new Test262Error("text " + String(74,83));}
"# = false := by kernel_rfl
theorem excluded_handler : admitted r#"var __saved__ = String.fromCodePoint;
delete String.fromCodePoint;
try { var __ret = new __saved__({valueOf(){throw new Test262Error();}}); throw new Test262Error("new worked"); }
catch (err) { if (err instanceof Test262Error) throw __ret; }
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var __saved__ = String.fromCodePoint;
delete String.fromCodePoint;
try { var __ret = new __saved__({valueOf(){throw new Test262Error();}}); throw new Test262Error("new worked"); }
catch (err) { if (err instanceof Test262Error) throw
err; }
"# = false := by kernel_rfl
theorem excluded_key : admitted r#"if (typeof String.fromCodePoint !== "function") {throw new Test262Error("kind " + typeof String.fromCodePoint);}
if (!(String.hasOwnProperty("other"))) {throw new Test262Error("own " + String.hasOwnProperty("fromCodePoint"));}
if (String.fromCodePoint.length !== 1) {throw new Test262Error("arity " + String.fromCodePoint.length);}
"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var __saved__ = String.fromCodePoint;
delete String.fromCodePoint;
if (__saved__(74, 83) !== "JS") {throw new Test262Error("text " + __saved__(74,83));}
x();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeAlias.Boundary.excluded_wrong_delete
#print axioms JsProof.Test262.StringCodeAlias.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCodeAlias.Boundary.excluded_handler
#print axioms JsProof.Test262.StringCodeAlias.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringCodeAlias.Boundary.excluded_key
#print axioms JsProof.Test262.StringCodeAlias.Boundary.excluded_tail

end JsProof.Test262.StringCodeAlias.Boundary
