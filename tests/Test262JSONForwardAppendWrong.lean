import Test262JSONForwardAppend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONForwardAppend.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONForwardAppend.lexAll s | none
  let c ← JSONForwardAppend.parse ts
  return JSONForwardAppend.check c

theorem stale_source : checked r#"{let lines=[];const output=JSON.parse('{"a":3,"b":{"r":1}}',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this.b.r='x';}return this[name];});assert.compareArray(lines,['[a]=3:3','[r]="x":1','[b]={"r":"x"}:undefined','[]={"a":3,"b":{"r":"x"}}:undefined']);}"# = some false := by kernel_rfl
theorem no_visit : checked r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[0]=3:3','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = some false := by kernel_rfl
theorem initial_snapshot : checked r#"{let lines=[];const output=JSON.parse('{"a":3,"b":{}}',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this.b.added='x';}return this[name];});assert.compareArray(lines,['[a]=3:3','[added]="x":undefined','[b]={}:undefined','[]={"a":3,"b":{"added":"x"}}:undefined']);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONForwardAppend.Wrong.stale_source
#print axioms JsProof.Test262.JSONForwardAppend.Wrong.no_visit
#print axioms JsProof.Test262.JSONForwardAppend.Wrong.initial_snapshot

end JsProof.Test262.JSONForwardAppend.Wrong
