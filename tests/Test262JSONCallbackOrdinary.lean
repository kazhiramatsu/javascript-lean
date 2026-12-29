import Test262JSONCallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONCallback.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONCallback.lexAll s | none
  let c ← JSONCallback.parse ts
  return JSONCallback.check c

theorem snapshot : checked r#"var record={get key(){delete this.next;return 7;},next:3};var transform=function(a,b){if(a==='next'){assert.sameValue(b,undefined);return 8;}return b;};assert.sameValue(JSON.stringify(record,transform),'{"key":7,"next":8}');assert.sameValue(JSON.stringify(record),'{"key":7}');"# = some true := by kernel_rfl
theorem two_visits : checked r#"var item={z:2}; assert.sameValue(JSON.stringify([item,item]),'[{"z":2},{"z":2}]');"# = some true := by kernel_rfl
theorem nested_hook : checked r#"var v=[];var x={via:v};v.toJSON=function(){return x;};assert.throws(TypeError,function(){JSON.stringify(x);});"# = some true := by kernel_rfl
theorem ancestor : checked r#"var parent={child:{get link(){return parent;},}};assert.throws(TypeError,function(){JSON.stringify(parent);});"# = some true := by kernel_rfl
theorem user_error : checked r#"assert.throws(Test262Error,function(){JSON.stringify({first:1,get second(){throw new Test262Error();}});});"# = some true := by kernel_rfl
theorem post_mutation : checked r#"var node={parent:1};node.parent=node;assert.throws(TypeError,function(){JSON.stringify(node);});node.parent=null;assert.sameValue(JSON.stringify(node),'{"parent":null}');"# = some true := by kernel_rfl
theorem push_back : checked r#"var links=[];links.push([[links]]);assert.throws(TypeError,function(){JSON.stringify(links);});"# = some true := by kernel_rfl
theorem ordered_replacement : checked r#"var holder={a:{b:1}};assert.throws(TypeError,function(){JSON.stringify(holder,function(k,v){if(k==="b"){return holder;}return v;});});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONCallback.Ordinary.snapshot
#print axioms JsProof.Test262.JSONCallback.Ordinary.two_visits
#print axioms JsProof.Test262.JSONCallback.Ordinary.nested_hook
#print axioms JsProof.Test262.JSONCallback.Ordinary.ancestor
#print axioms JsProof.Test262.JSONCallback.Ordinary.user_error
#print axioms JsProof.Test262.JSONCallback.Ordinary.post_mutation
#print axioms JsProof.Test262.JSONCallback.Ordinary.push_back
#print axioms JsProof.Test262.JSONCallback.Ordinary.ordered_replacement

end JsProof.Test262.JSONCallback.Ordinary
