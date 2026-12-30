import Test262StringSplitFault
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitFault.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitFault.lexAll s | none
  let c ← StringSplitFault.parse ts
  return StringSplitFault.check c

theorem separator_before_zero : checked r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var needle={};needle.toString=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xx'.split(needle,0); }, 'expected');"# = some true := by kernel_rfl
theorem limit_first : checked r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var sep={}; sep[Symbol.toPrimitive]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; var bound={};bound[Symbol.toPrimitive]=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xy'.split(sep,bound); }, 'expected');"# = some true := by kernel_rfl
theorem hook_first : checked r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var f=String.prototype.split; var target={};target.toString=function(){throw new EventFault('wrong');}; var bypass={}; bypass[Symbol.split]=function(){}; try{f.call(target,bypass,Symbol());} catch(fault) {assert.sameValue(fault,undefined,'bypass');} var sep={}; sep[Symbol.toPrimitive]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; assert.throws(EventFault, function(){ f.call(target,sep,Symbol()); }, 'expected');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSplitFault.Ordinary.separator_before_zero
#print axioms JsProof.Test262.StringSplitFault.Ordinary.limit_first
#print axioms JsProof.Test262.StringSplitFault.Ordinary.hook_first

end JsProof.Test262.StringSplitFault.Ordinary
