import Test262StringSplitFault
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitFault.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitFault.lexAll s | return false
  return (StringSplitFault.parse ts).isSome

theorem excluded_other_ctor : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var needle={};needle.toString=function(){throw new EventFault();}; assert.throws(Test262Error, function(){ 'xx'.split(needle,0); }, 'expected');"# = false := by kernel_rfl
theorem excluded_guard : admitted r#"function EventFault(message) { this.message = message && ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var needle={};needle.toString=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xx'.split(needle,0); }, 'expected');"# = false := by kernel_rfl
theorem excluded_sep_ref : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var needle={};needle.toString=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xx'.split(second,0); }, 'expected');"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var sep={}; sep[Symbol.splitter]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; var bound={};bound[Symbol.toPrimitive]=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xy'.split(sep,bound); }, 'expected');"# = false := by kernel_rfl
theorem excluded_throw_break : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var sep={}; sep[Symbol.toPrimitive]=function(){throw
new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; var bound={};bound[Symbol.toPrimitive]=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xy'.split(sep,bound); }, 'expected');"# = false := by kernel_rfl
theorem excluded_wrong_limit : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var sep={}; sep[Symbol.toPrimitive]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; var bound={};bound[Symbol.toPrimitive]=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xy'.split(sep,needle); }, 'expected');"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var f=String.prototype.split; var target={};target.toString=function(){throw new EventFault('wrong');}; var bypass={}; bypass[Symbol.split]=function(){}; try{f.call(target,bypass,Symbol());} catch(fault) {assert.sameValue(fault,undefined,'bypass');} var sep={}; sep[Symbol.toPrimitive]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; assert.throws(EventFault, function(){ g.call(target,sep,Symbol()); }, 'expected');"# = false := by kernel_rfl
theorem excluded_overridden : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var f=String.prototype.split; var target={};target.toString=function(){throw new EventFault('wrong');}; var bypass={}; bypass[Symbol.split]=function(){throw new EventFault();}; try{f.call(target,bypass,Symbol());} catch(fault) {assert.sameValue(fault,undefined,'bypass');} var sep={}; sep[Symbol.toPrimitive]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; assert.throws(EventFault, function(){ f.call(target,sep,Symbol()); }, 'expected');"# = false := by kernel_rfl
theorem excluded_inexact : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var f=String.prototype.split; var target={};target.toString=function(){throw new EventFault('wrong');}; var bypass={}; bypass[Symbol.split]=function(){}; try{f.call(target,bypass,Symbol());} catch(fault) {assert.sameValue(other,undefined,'bypass');} var sep={}; sep[Symbol.toPrimitive]=function(){throw new Test262Error('poison');}; sep.valueOf=function(){throw new Test262Error('trap');}; assert.throws(EventFault, function(){ f.call(target,sep,Symbol()); }, 'expected');"# = false := by kernel_rfl
theorem excluded_trail : admitted r#"function EventFault(message) { this.message = message || ''; } EventFault.prototype.toString=function(){return 'fault ' + this.message;}; var needle={};needle.toString=function(){throw new EventFault();}; assert.throws(EventFault, function(){ 'xx'.split(needle,0); }, 'expected'); probe();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_other_ctor
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_guard
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_sep_ref
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_proto
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_throw_break
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_wrong_limit
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_unbound
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_overridden
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_inexact
#print axioms JsProof.Test262.StringSplitFault.Boundary.excluded_trail

end JsProof.Test262.StringSplitFault.Boundary
