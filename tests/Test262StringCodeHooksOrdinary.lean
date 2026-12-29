import Test262StringCodeHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeHooks.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeHooks.lexAll s | none
  let c ← StringCodeHooks.parse ts
  return StringCodeHooks.check c

theorem both_hooks : checked r#"var sourceValue = {valueOf:function(){return {}}, toString:function(){return '77'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 77) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
"# = some true := by kernel_rfl
theorem current : checked r#"var sourceValue = {valueOf:function(){return 20},toString:function(){throw 'unused'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 20) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
var sourceValue = {valueOf:function(){return {}}, toString:function(){return '77'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 77) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
"# = some true := by kernel_rfl
theorem guarded : checked r#"try { var sourceValue = {valueOf:function(){return 20},toString:function(){throw 'unused'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 20) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
} catch(failed) { if (failed === "unused") {throw new Test262Error("wrong method");} else {throw new Test262Error("unexpected " + (failed));} }
"# = some true := by kernel_rfl
theorem text_throw : checked r#"try { var inputBox = {valueOf:function(){throw "held"}, toString:function(){return 5}}; inputBox >>> 0; throw new Test262Error("done " + (inputBox >>> 0)); } catch (caught) { if (caught !== "held") { throw new Test262Error("bad " + (caught)); } }
"# = some true := by kernel_rfl
theorem native_throw : checked r#"try { var inputBox = {valueOf:function(){return {}}, toString:function(){return {}}}; inputBox >>> 0; throw new Test262Error("done " + (inputBox >>> 0)); } catch (caught) { if ((caught instanceof TypeError) !== true) { throw new Test262Error("bad " + (caught)); } }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCodeHooks.Ordinary.both_hooks
#print axioms JsProof.Test262.StringCodeHooks.Ordinary.current
#print axioms JsProof.Test262.StringCodeHooks.Ordinary.guarded
#print axioms JsProof.Test262.StringCodeHooks.Ordinary.text_throw
#print axioms JsProof.Test262.StringCodeHooks.Ordinary.native_throw

end JsProof.Test262.StringCodeHooks.Ordinary
