import Test262RegExpNewTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNewTarget.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNewTarget.lexAll s | none
  let c ← RegExpNewTarget.parse ts
  return RegExpNewTarget.check c

theorem early : checked r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,true);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = some false := by kernel_rfl
theorem stale : checked r#"var active=false; var seed=/h/; var mode={toString(){assert.sameValue(active,false);return 'ig';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=true;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,true);"# = some false := by kernel_rfl
theorem late : checked r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNewTarget.Wrong.early
#print axioms JsProof.Test262.RegExpNewTarget.Wrong.stale
#print axioms JsProof.Test262.RegExpNewTarget.Wrong.late

end JsProof.Test262.RegExpNewTarget.Wrong
