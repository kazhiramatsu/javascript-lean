import Test262EntryArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryArray.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← EntryArray.parse ts
  return EntryArray.check m helper p

theorem ordered_write : checked .both false r#"var cells=[['x',8],['z',5],['x',7]];var fresh=Object.fromEntries(cells);assert.sameValue(fresh.x,7);assert.sameValue(fresh.z,5);assert.sameValue(Object.keys(fresh).length,2);"# = some true := by kernel_rfl
theorem ordinary_parent : checked .both false r#"var table=Object.fromEntries([['x',4]]);assert.sameValue(Object.getPrototypeOf(table),Object.prototype);"# = some true := by kernel_rfl
theorem separate_symbol : checked .both false r#"var token=Symbol();var table=Object.fromEntries([[token,'tag'],['token','data']]);assert.sameValue(table[token],'tag');assert.sameValue(table.token,'data');assert.sameValue(Object.keys(table).length,1);"# = some true := by kernel_rfl
theorem boxed_pair : checked .both false r#"var table=Object.fromEntries([Object('ry'),new String('qe')]);assert.sameValue(table.r,'y');assert.sameValue(table.q,'e');"# = some true := by kernel_rfl
theorem short_box : checked .both false r#"var table=Object.fromEntries([Object('p')]);assert.sameValue(table.p,undefined);assert.sameValue(Object.keys(table).length,1);"# = some true := by kernel_rfl
theorem custom_conversion : checked .both false r#"var keyTag={[Symbol.toPrimitive]:function(kind){assert.sameValue(kind,'string');return 'size';},};var table=Object.fromEntries([[keyTag,42]]);assert.sameValue(table.size,42);"# = some true := by kernel_rfl
theorem own_creation : checked .both false r#"Object.defineProperty(Object.prototype,'inheritedEntry',{get:function(){throw new Test262Error('get');},set:function(){throw new Test262Error('set');}});var table=Object.fromEntries([['inheritedEntry',5]]);assert.sameValue(table.inheritedEntry,5);"# = some true := by kernel_rfl
theorem raw_string : checked .both false r#"assert.sameValue(typeof Object.fromEntries,'function');assert.throws(TypeError,function(){Object.fromEntries([['x',7],'rs']);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EntryArray.Ordinary.ordered_write
#print axioms JsProof.Test262.EntryArray.Ordinary.ordinary_parent
#print axioms JsProof.Test262.EntryArray.Ordinary.separate_symbol
#print axioms JsProof.Test262.EntryArray.Ordinary.boxed_pair
#print axioms JsProof.Test262.EntryArray.Ordinary.short_box
#print axioms JsProof.Test262.EntryArray.Ordinary.custom_conversion
#print axioms JsProof.Test262.EntryArray.Ordinary.own_creation
#print axioms JsProof.Test262.EntryArray.Ordinary.raw_string
end JsProof.Test262.EntryArray.Ordinary
