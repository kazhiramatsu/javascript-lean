import Test262StringCodeHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeHooks.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringCodeHooks.lexAll s | return false
  return (StringCodeHooks.parse ts).isSome

theorem excluded_implicit : admitted r#"var sourceValue = {valueOf:function(){return {}}, toString:function(){return '77'}} if (String.fromCharCode(sourceValue).charCodeAt(0) !== 77) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String = {valueOf:function(){return {}}, toString:function(){return '77'}}
if (String.fromCharCode(String).charCodeAt(0) !== 77) {throw new Test262Error("unit " + (String.fromCharCode(String).charCodeAt(0)));}
"# = false := by kernel_rfl
theorem excluded_delimiter : admitted r#"try { var inputBox = {valueOf:function(){throw "held"}, toString:function(){return 5}}; inputBox > >> 0; throw new Test262Error("done " + (inputBox >>> 0)); } catch (caught) { if (caught !== "held") { throw new Test262Error("bad " + (caught)); } }
"# = false := by kernel_rfl
theorem excluded_declared : admitted r#"var otherValue = {valueOf:function(){return {}}, toString:function(){return '77'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 77) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
"# = false := by kernel_rfl
theorem excluded_unavailable : admitted r#"try { var sourceValue = {valueOf:function(){return 20},toString:function(){throw 'unused'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 20) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
} catch(failed) { if (other === "unused") {throw new Test262Error("wrong method");} else {throw new Test262Error("unexpected " + (failed));} }
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"try { var inputBox = {valueOf:function(){throw
"held"}, toString:function(){return 5}}; inputBox >>> 0; throw new Test262Error("done " + (inputBox >>> 0)); } catch (caught) { if (caught !== "held") { throw new Test262Error("bad " + (caught)); } }
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var sourceValue = {valueOf:function(){return {}}, toString:function(){return '77'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 77) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
x();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_implicit
#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_delimiter
#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_declared
#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_unavailable
#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringCodeHooks.Boundary.excluded_trailing

end JsProof.Test262.StringCodeHooks.Boundary
