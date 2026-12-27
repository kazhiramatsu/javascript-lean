import Test262Accessor
import Test262Reflexivity

/-! Parsed programs outside the closed evaluation domain. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorScripts.Unsupported

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem missing_callback : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});assert(arr.every(cb));"# = some false := by kernel_rfl

theorem callback_collision : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}function cb(){return true;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem unknown_getter : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return missing;}});function cb(x){return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem unknown_effect : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){unbound=2;return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem guarded_text : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return '2';}});function cb(x){return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem guarded_object : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return {};}});function cb(x){return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem formal_write : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){x=3;return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem formal_increment : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){x++;return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem no_call : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(true);"# = some false := by kernel_rfl

theorem no_assertion : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}arr.every(cb);"# = some false := by kernel_rfl

theorem accessor_overwrite : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}arr[0]=2;assert(arr.every(cb));"# = some false := by kernel_rfl

theorem non_configurable : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}Object.defineProperty(arr,0,{value:2});assert(arr.every(cb));"# = some false := by kernel_rfl

theorem early_construction : checked r#"var item=new Con();var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem no_this : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return this;}assert(arr.every(cb));"# = some false := by kernel_rfl

theorem getter_unhandled : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){throw new RangeError();}});function cb(x){return x>=1;}assert(arr.every(cb));"# = some false := by kernel_rfl

end JsProof.Test262.AccessorScripts.Unsupported

#print axioms JsProof.Test262.AccessorScripts.Unsupported.missing_callback
#print axioms JsProof.Test262.AccessorScripts.Unsupported.callback_collision
#print axioms JsProof.Test262.AccessorScripts.Unsupported.unknown_getter
#print axioms JsProof.Test262.AccessorScripts.Unsupported.unknown_effect
#print axioms JsProof.Test262.AccessorScripts.Unsupported.guarded_text
#print axioms JsProof.Test262.AccessorScripts.Unsupported.guarded_object
#print axioms JsProof.Test262.AccessorScripts.Unsupported.formal_write
#print axioms JsProof.Test262.AccessorScripts.Unsupported.formal_increment
#print axioms JsProof.Test262.AccessorScripts.Unsupported.no_call
#print axioms JsProof.Test262.AccessorScripts.Unsupported.no_assertion
#print axioms JsProof.Test262.AccessorScripts.Unsupported.accessor_overwrite
#print axioms JsProof.Test262.AccessorScripts.Unsupported.non_configurable
#print axioms JsProof.Test262.AccessorScripts.Unsupported.early_construction
#print axioms JsProof.Test262.AccessorScripts.Unsupported.no_this
#print axioms JsProof.Test262.AccessorScripts.Unsupported.getter_unhandled
