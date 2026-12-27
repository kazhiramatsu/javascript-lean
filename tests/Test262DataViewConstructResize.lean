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

theorem resize_count : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(3); want=RangeError; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some true := by kernel_rfl

theorem resize_offset : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(3); want=RangeError; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,4],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some true := by kernel_rfl

theorem resize_zero : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(0); want=RangeError; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some true := by kernel_rfl

theorem resize_equal : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(4); want=null; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some true := by kernel_rfl

theorem resize_wrong_slot : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(3); want=TypeError; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some false := by kernel_rfl

theorem resize_false_success : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(3); want=null; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some false := by kernel_rfl

theorem resize_denied : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(3); want=RangeError; } catch (tag) { want=RangeError; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some false := by kernel_rfl

theorem resize_exact : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,"prototype",{get:function(){ try { block.resize(4); want=RangeError; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConstruct.Controls

#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_count
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_offset
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_zero
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_equal
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_wrong_slot
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_false_success
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_denied
#print axioms JsProof.Test262.DataViewConstruct.Controls.resize_exact
