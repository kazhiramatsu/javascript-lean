import Test262StringSplitOrder
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSplitOrder.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem abrupt_limit : checked r#"var divider={toString(){throw 'left';}}
var stop={valueOf(){throw 'right';}}
var recv=new Number(34.25); Number.prototype.split=String.prototype.split; try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}"# = some true := by kernel_rfl

theorem abrupt_fallback : checked r#"var divider={toString(){throw 'left';}}
var stop={valueOf(){return {};},toString(){throw 'next';}}
var recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'next','observed');}"# = some true := by kernel_rfl

theorem abrupt_zero : checked r#"var divider={toString(){throw 'left';}}
var stop={valueOf(){return 0;}}
var recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'left','observed');}"# = some true := by kernel_rfl

theorem abrupt_exception : checked r#"let tail={toString(){},valueOf(){throw new Test262Error();}}; assert.throws(Test262Error,()=>{ 'r'.split('a',tail); });"# = some true := by kernel_rfl

theorem abrupt_priority : checked r#"var divider={toString(){throw 'left';}}
var stop={valueOf(){throw 'right';}}
var recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'left','observed');}"# = some false := by kernel_rfl

theorem abrupt_wrong : checked r#"var divider={toString(){throw 'left';}}
var stop={valueOf(){return {};},toString(){throw 'next';}}
var recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'left','observed');}"# = some false := by kernel_rfl

theorem abrupt_fake : checked r#"var divider={toString(){return 'y';}}
var stop={valueOf(){return 0;}}
var recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'left','observed');}"# = some false := by kernel_rfl

theorem abrupt_class : checked r#"let tail={toString(){},valueOf(){throw 'wrong';}}; assert.throws(Test262Error,()=>{ 'r'.split('a',tail); });"# = some false := by kernel_rfl

end JsProof.Test262.StringSplitOrder.Controls

#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_limit
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_fallback
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_zero
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_exception
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_priority
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_wrong
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_fake
#print axioms JsProof.Test262.StringSplitOrder.Controls.abrupt_class
