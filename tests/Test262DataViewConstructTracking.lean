import Test262DataViewConstruct
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewConstruct.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem tracking_growth : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(9); want=7; } catch (tag) { want=3; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,want);"# = some true := by kernel_rfl

theorem tracking_shrink : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(2); want=0; } catch (tag) { want=3; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,want);"# = some true := by kernel_rfl

theorem tracking_fixed : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(4);  } catch (tag) {  } }}); var got=Reflect.construct(DataView,[block,2,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,2);"# = some true := by kernel_rfl

theorem tracking_excess : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(10); want=8; } catch (tag) { want=3; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,want);"# = some true := by kernel_rfl

theorem tracking_stale : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(9); want=3; } catch (tag) { want=3; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,want);"# = some false := by kernel_rfl

theorem tracking_lost_refusal : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(2); want=0; } catch (tag) { want=0; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,want);"# = some false := by kernel_rfl

theorem tracking_bad_default : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(9); want=7; } catch (tag) { want=3; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,Object); assert.sameValue(got.byteLength,want);"# = some false := by kernel_rfl

theorem tracking_explicit : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(4);  } catch (tag) {  } }}); var got=Reflect.construct(DataView,[block,2,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,3);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConstruct.Controls

#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_growth
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_shrink
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_fixed
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_excess
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_stale
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_lost_refusal
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_bad_default
#print axioms JsProof.Test262.DataViewConstruct.Controls.tracking_explicit
