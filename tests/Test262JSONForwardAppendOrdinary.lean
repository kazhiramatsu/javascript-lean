import Test262JSONForwardAppend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONForwardAppend.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONForwardAppend.lexAll s | none
  let c ← JSONForwardAppend.parse ts
  return JSONForwardAppend.check c

theorem new_element : checked r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = some true := by kernel_rfl
theorem new_key : checked r#"{let lines=[];const output=JSON.parse('{"a":3,"b":{}}',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this.b.added='x';}return this[name];});assert.compareArray(lines,['[a]=3:3','[added]="x":undefined','[b]={"added":"x"}:undefined','[]={"a":3,"b":{"added":"x"}}:undefined']);}"# = some true := by kernel_rfl
theorem empty_lists : checked r#"{let lines=[];const output=JSON.parse('[]',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[]=[]:undefined']);}{let lines=[];const output=JSON.parse('[]',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[]=[]:undefined']);}"# = some true := by kernel_rfl
theorem changed_origin : checked r#"{let lines=[];const output=JSON.parse('{"a":3,"b":{"r":1}}',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this.b.r='x';}return this[name];});assert.compareArray(lines,['[a]=3:3','[r]="x":undefined','[b]={"r":"x"}:undefined','[]={"a":3,"b":{"r":"x"}}:undefined']);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONForwardAppend.Ordinary.new_element
#print axioms JsProof.Test262.JSONForwardAppend.Ordinary.new_key
#print axioms JsProof.Test262.JSONForwardAppend.Ordinary.empty_lists
#print axioms JsProof.Test262.JSONForwardAppend.Ordinary.changed_origin

end JsProof.Test262.JSONForwardAppend.Ordinary
