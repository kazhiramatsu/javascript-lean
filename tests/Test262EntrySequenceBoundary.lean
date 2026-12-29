import Test262EntrySequence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntrySequence.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EntrySequence.lexAll s | return false
  return (EntrySequence.parse ts).isSome

theorem excluded_split_update : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
+ +k;return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_different_counter : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
++wrong;return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_different_ord : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===3){
++k;return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_actual_arrow : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
=>k;return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_bad_key : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
++k;return {done:false,value:{'2':'u0','1':'u1',get [Symbol.iterator](){throw new Test262Error('bad');},},};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_bad_receiver : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
++k;Object.prototype[Symbol.iterator]=function(){throw new Test262Error('array');};return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_lost_return : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
++k;return
{done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_call_suffix : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
++k;return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var obj=Object.fromEntries(other);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_hidden_call : admitted r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u',f()),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(notes,['create','step0','au.','bu?','cu!','step1',],'trace');assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_unobserved : admitted r#"var notes=[];function unit(t){return {get '0'(){notes.push('a'+t+'.');return {toString:function(){notes.push('c'+t+'!');return t+'0';},};},get '1'(){notes.push('b'+t+'?');return t+'1';},};}var data={[Symbol.iterator]:function(){notes.push('create');var k=0;return {next:function(){notes.push('step'+k);if(k===0){
++k;return {done:false,value:unit('u','unused'),};}else {return {done:true,};}},};},};var obj=Object.fromEntries(data);assert.compareArray(arr),['create','step0','au.','bu?','cu!','step1',],'trace');assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl
theorem excluded_shadow_result : admitted r#"var data={[Symbol.iterator]:function(){var k=0;return {next:function(){if(k===0){
++k;return {done:false,value:['u0','u1'],};}else {return {done:true,};}},};},};var data=Object.fromEntries(data);assert.sameValue(obj['u0'],'u1');"# = false := by kernel_rfl

#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_split_update
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_different_counter
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_different_ord
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_actual_arrow
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_bad_key
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_bad_receiver
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_lost_return
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_call_suffix
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_hidden_call
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_unobserved
#print axioms JsProof.Test262.EntrySequence.Boundary.excluded_shadow_result
end JsProof.Test262.EntrySequence.Boundary
