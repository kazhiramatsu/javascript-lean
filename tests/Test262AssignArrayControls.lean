import Test262AssignArray
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrayAssignments.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem source_length : checked r#"var target=[5,6,7]; var result=Object.assign(target,[8]); assert.compareArray(result,[8,6,7]);"# = some true := by kernel_rfl

theorem not_truncated : checked r#"var target=[5,6,7]; var result=Object.assign(target,[8]); assert.compareArray(result,[8]);"# = some false := by kernel_rfl

theorem sparse : checked r#"var target=[8,7]; var sparseArraySource=[]; sparseArraySource[3]=1;
var result=Object.assign(target,sparseArraySource); assert.compareArray(result,[8,7,undefined,1]);"# = some true := by kernel_rfl

theorem missing_not_undefined : checked r#"var target=[8,7]; var sparseArraySource=[]; sparseArraySource[3]=1;
var result=Object.assign(target,sparseArraySource); assert.compareArray(result,[undefined,undefined,undefined,1]);"# = some false := by kernel_rfl

theorem maximal_index : checked r#"var target=[]; var result=Object.assign(target,{4294967294:7});
assert.sameValue(result["length"],4294967295); assert.sameValue(result[4294967294],7);"# = some true := by kernel_rfl

theorem maximal_shrink : checked r#"var target=[]; var result=Object.assign(target,{4294967294:7},{length:0});
assert.compareArray(result,[]); assert.sameValue(result[4294967294],undefined);"# = some true := by kernel_rfl

theorem named_not_element : checked r#"var target=[]; var result=Object.assign(target,{"01":4,"-0":1,"1.5":2,"4294967295":3});
assert.compareArray(result,[]); assert.sameValue(result["01"],4); assert.sameValue(result[4294967295],3);"# = some true := by kernel_rfl

theorem not_noncanonical : checked r#"var target=[]; var result=Object.assign(target,{"01":4}); assert.sameValue(result["length"],2);"# = some false := by kernel_rfl

theorem ordinary_sort : checked r#"var target=[8,7]; var result=Object.assign(target,{length:0,2:4}); assert.compareArray(result,[]);"# = some true := by kernel_rfl

theorem proxy_order : checked r#"var target=[8,7]; var accordionSource=new Proxy({length:0,2:4},{ownKeys:function(){return ["length","2"];}});
var result=Object.assign(target,accordionSource); assert.compareArray(result,[undefined,undefined,4]);"# = some true := by kernel_rfl

theorem not_sorted_proxy : checked r#"var target=[8,7]; var accordionSource=new Proxy({length:0,2:4},{ownKeys:function(){return ["length","2"];}});
var result=Object.assign(target,accordionSource); assert.compareArray(result,[]);"# = some false := by kernel_rfl

theorem duplicate_keys : checked r#"var target=[1]; var accordionSource=new Proxy({length:0},{ownKeys:function(){return ["length","length"];}});
assert.throws(TypeError,function(){Object.assign(target,accordionSource);}); assert.compareArray(target,[1]);"# = some true := by kernel_rfl

theorem zero_sign : checked r#"var target=[1]; var result=Object.assign(target,{length:-0}); assert.sameValue(result["length"],0);"# = some true := by kernel_rfl

theorem not_signed_length : checked r#"var target=[1]; var result=Object.assign(target,{length:-0}); assert.sameValue(result["length"],-0);"# = some false := by kernel_rfl

theorem signed_element : checked r#"var target=[]; var result=Object.assign(target,[-0]); assert.compareArray(result,[-0]);"# = some true := by kernel_rfl

theorem signed_difference : checked r#"var target=[]; var result=Object.assign(target,[-0]); assert.compareArray(result,[0]);"# = some false := by kernel_rfl

theorem lock_at_one : checked r#"var target=[1,2,3,4]; Object.defineProperty(target,"1",{configurable:false});
assert.throws(TypeError,function(){Object.assign(target,{length:0});}); assert.compareArray(target,[1,2]);"# = some true := by kernel_rfl

theorem no_rollback : checked r#"var target=[1,2,3,4]; Object.defineProperty(target,"1",{configurable:false});
assert.throws(TypeError,function(){Object.assign(target,{length:0});}); assert.compareArray(target,[1,2,3,4]);"# = some false := by kernel_rfl

theorem stop_later_sources : checked r#"var target=[1,2,3,4]; Object.defineProperty(target,"1",{configurable:false});
assert.throws(TypeError,function(){Object.assign(target,{0:9},{length:0},{0:7});}); assert.compareArray(target,[9,2]);"# = some true := by kernel_rfl

theorem skip_later_keys : checked r#"var target=[1,2,3,4]; Object.defineProperty(target,"1",{configurable:false});
assert.throws(TypeError,function(){Object.assign(target,{length:0,"01":7});}); assert.sameValue(target["01"],undefined);"# = some true := by kernel_rfl

theorem readonly_length : checked r#"var target=[3,4]; Object.defineProperty(target,"length",{writable:false});
assert.throws(TypeError,function(){Object.assign(target,{0:7,2:8});}); assert.compareArray(target,[7,4]);"# = some true := by kernel_rfl

theorem locked_invalid : checked r#"var target=[1]; Object.defineProperty(target,"length",{writable:false});
assert.throws(TypeError,function(){Object.assign(target,{length:-1});}); assert.compareArray(target,[1]);"# = some true := by kernel_rfl

theorem too_large : checked r#"var target=[1]; assert.throws(RangeError,function(){Object.assign(target,{length:4294967296});});
assert.compareArray(target,[1]);"# = some true := by kernel_rfl

theorem invalid_before_next : checked r#"var target=[1]; assert.throws(RangeError,function(){Object.assign(target,{0:7,length:-1},{1:9});});
assert.compareArray(target,[7]);"# = some true := by kernel_rfl

theorem wrong_exception : checked r#"var target=[1]; assert.throws(TypeError,function(){Object.assign(target,{length:-1});});"# = some false := by kernel_rfl

theorem alias : checked r#"var target=[1]; var result=Object.assign(target,target,{3:4},target);
assert.sameValue(result,target); assert.compareArray(result,[1,undefined,undefined,4]);"# = some true := by kernel_rfl

end JsProof.Test262.ArrayAssignments.Controls

#print axioms JsProof.Test262.ArrayAssignments.Controls.source_length
#print axioms JsProof.Test262.ArrayAssignments.Controls.not_truncated
#print axioms JsProof.Test262.ArrayAssignments.Controls.sparse
#print axioms JsProof.Test262.ArrayAssignments.Controls.missing_not_undefined
#print axioms JsProof.Test262.ArrayAssignments.Controls.maximal_index
#print axioms JsProof.Test262.ArrayAssignments.Controls.maximal_shrink
#print axioms JsProof.Test262.ArrayAssignments.Controls.named_not_element
#print axioms JsProof.Test262.ArrayAssignments.Controls.not_noncanonical
#print axioms JsProof.Test262.ArrayAssignments.Controls.ordinary_sort
#print axioms JsProof.Test262.ArrayAssignments.Controls.proxy_order
#print axioms JsProof.Test262.ArrayAssignments.Controls.not_sorted_proxy
#print axioms JsProof.Test262.ArrayAssignments.Controls.duplicate_keys
#print axioms JsProof.Test262.ArrayAssignments.Controls.zero_sign
#print axioms JsProof.Test262.ArrayAssignments.Controls.not_signed_length
#print axioms JsProof.Test262.ArrayAssignments.Controls.signed_element
#print axioms JsProof.Test262.ArrayAssignments.Controls.signed_difference
#print axioms JsProof.Test262.ArrayAssignments.Controls.lock_at_one
#print axioms JsProof.Test262.ArrayAssignments.Controls.no_rollback
#print axioms JsProof.Test262.ArrayAssignments.Controls.stop_later_sources
#print axioms JsProof.Test262.ArrayAssignments.Controls.skip_later_keys
#print axioms JsProof.Test262.ArrayAssignments.Controls.readonly_length
#print axioms JsProof.Test262.ArrayAssignments.Controls.locked_invalid
#print axioms JsProof.Test262.ArrayAssignments.Controls.too_large
#print axioms JsProof.Test262.ArrayAssignments.Controls.invalid_before_next
#print axioms JsProof.Test262.ArrayAssignments.Controls.wrong_exception
#print axioms JsProof.Test262.ArrayAssignments.Controls.alias
