import Test262RegExpNewTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNewTarget.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNewTarget.lexAll s | none
  let c ← RegExpNewTarget.parse ts
  return RegExpNewTarget.check c

theorem descending : checked r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = some true := by kernel_rfl
theorem empty_flags : checked r#"var active=false; var seed=/M/; var mode={toString(){assert.sameValue(active,true);return '';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=true;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,true);"# = some true := by kernel_rfl
theorem multiple : checked r#"var active=true; var seed=/n/; var mode={toString(){assert.sameValue(active,true);return 'gy';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=true;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,true);"# = some true := by kernel_rfl
theorem unset : checked r#"var active=false; var seed=/1/; var mode={toString(){assert.sameValue(active,false);return 'm';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpNewTarget.Ordinary.descending
#print axioms JsProof.Test262.RegExpNewTarget.Ordinary.empty_flags
#print axioms JsProof.Test262.RegExpNewTarget.Ordinary.multiple
#print axioms JsProof.Test262.RegExpNewTarget.Ordinary.unset

end JsProof.Test262.RegExpNewTarget.Ordinary
