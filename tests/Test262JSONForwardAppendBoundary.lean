import Test262JSONForwardAppend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONForwardAppend.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONForwardAppend.lexAll s | return false
  return (JSONForwardAppend.parse ts).isSome

theorem excluded_holder : admitted r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return item;});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = false := by kernel_rfl
theorem excluded_payload : admitted r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push(item);}return this[name];});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"{let lines=[];const output=JSON.parse('[3,[]]',function JSON(name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = false := by kernel_rfl
theorem excluded_branch : admitted r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item!==3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = false := by kernel_rfl
theorem excluded_arbitrary : admitted r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${name}]=${eval(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"{let lines=[];const output=JSON.parse('{"a":3,"b":{}}',function (name,item,{source}){lines.push(`[${name}]=${JSON.stringify(item)}:${source}`);if(item===3){this.b.__proto__='x';}return this[name];});assert.compareArray(lines,['[a]=3:3','[added]="x":undefined','[b]={"added":"x"}:undefined','[]={"a":3,"b":{"added":"x"}}:undefined']);}"# = false := by kernel_rfl
theorem excluded_captured : admitted r#"{let lines=[];const output=JSON.parse('[3,[]]',function visit(name,item,{source}){lines.push(`[${item}]=${JSON.stringify(item)}:${source}`);if(item===3){this[1].push('z');}return this[name];});assert.compareArray(lines,['[0]=3:3','[0]="z":undefined','[1]=["z"]:undefined','[]=[3,["z"]]:undefined']);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_holder
#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_payload
#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_branch
#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_arbitrary
#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_setter
#print axioms JsProof.Test262.JSONForwardAppend.Boundary.excluded_captured

end JsProof.Test262.JSONForwardAppend.Boundary
