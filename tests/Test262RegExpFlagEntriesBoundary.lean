import Test262RegExpFlagEntries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagEntries.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFlagEntries.lexAll s | return false
  return (RegExpFlagEntries.parse ts).isSome

theorem excluded_loop : admitted r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/a/d,[true]);function yes(x,a){for(var j=0;k<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = false := by kernel_rfl
theorem excluded_body : admitted r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/a/d,[true]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],x[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/a/d,[true]);function yes(names,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = false := by kernel_rfl
theorem excluded_interpolation : admitted r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${other} here`);}yes(/a/d,[true]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/a/d,[true]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x,n);}"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"var names=["flags",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/a/d,[true]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagEntries.Boundary.excluded_loop
#print axioms JsProof.Test262.RegExpFlagEntries.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpFlagEntries.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpFlagEntries.Boundary.excluded_interpolation
#print axioms JsProof.Test262.RegExpFlagEntries.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpFlagEntries.Boundary.excluded_flag

end JsProof.Test262.RegExpFlagEntries.Boundary
