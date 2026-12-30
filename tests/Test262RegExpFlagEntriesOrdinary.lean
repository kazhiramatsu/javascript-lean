import Test262RegExpFlagEntries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagEntries.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagEntries.lexAll s | none
  let c ← RegExpFlagEntries.parse ts
  return RegExpFlagEntries.check c

theorem brand : checked r#"var names=["dotAll","hasIndices","global",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}yes(/xy/ds,[true,true,false]);yes(RegExp('H','g'),[false,false,true]);no(new Proxy({},{get(){return false;}}));no({dotAll:true});function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = some true := by kernel_rfl
theorem omitted : checked r#"var names=["hasIndices",];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined,`no ${name} here`);}no();no(null);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = some true := by kernel_rfl
theorem inactive : checked r#"var names=["unicode"];for(var name of names){assert.sameValue(RegExp.prototype[name],undefined);}yes(/p/,[false]);function yes(x,a){for(var j=0;j<names.length;j++){assert.sameValue(x[names[j]],a[j]);}}function no(x){for(var n of names){assert.throws(TypeError,()=>pick(x,n));}}function pick(x,n){return Object.getOwnPropertyDescriptor(RegExp.prototype,n).get.call(x);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagEntries.Ordinary.brand
#print axioms JsProof.Test262.RegExpFlagEntries.Ordinary.omitted
#print axioms JsProof.Test262.RegExpFlagEntries.Ordinary.inactive

end JsProof.Test262.RegExpFlagEntries.Ordinary
