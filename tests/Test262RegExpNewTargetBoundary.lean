import Test262RegExpNewTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNewTarget.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpNewTarget.lexAll s | return false
  return (RegExpNewTarget.parse ts).isSome

theorem excluded_unexpected : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(v){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl
theorem excluded_replacement : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'constructor',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl
theorem excluded_order : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[mode,seed],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty((()=>{}).bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var Reflect=true; var seed=/q/; var mode={toString(){assert.sameValue(Reflect,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){Reflect=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(Reflect,false);"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return
RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);mode.id=1;"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'ii';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){active=false;return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl
theorem excluded_partial_body : admitted r#"var active=true; var seed=/q/; var mode={toString(){assert.sameValue(active,false);return 'i';}}; var copy=Reflect.construct(RegExp,[seed,mode],Object.defineProperty(function(){}.bind(null),'prototype',{get(){return RegExp.prototype;}}));assert.sameValue(Object.getPrototypeOf(copy),RegExp.prototype);assert.sameValue(active,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_unexpected
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_replacement
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_order
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_arrow
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpNewTarget.Boundary.excluded_partial_body

end JsProof.Test262.RegExpNewTarget.Boundary
