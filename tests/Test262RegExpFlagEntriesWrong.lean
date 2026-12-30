import Test262RegExpFlagEntries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagEntries.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagEntries.lexAll s | none
  let c ← RegExpFlagEntries.parse ts
  return RegExpFlagEntries.check c

theorem swapped : checked r#"var names=["global","multiline"];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/g/m,[true,false]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = some false := by kernel_rfl
theorem proxy_as_flag : checked r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(RegExp('aa',''),[true]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagEntries.Wrong.swapped
#print axioms JsProof.Test262.RegExpFlagEntries.Wrong.proxy_as_flag

end JsProof.Test262.RegExpFlagEntries.Wrong
