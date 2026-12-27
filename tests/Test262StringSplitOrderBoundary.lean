import Test262StringSplitOrder
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitOrder.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem double : accepted "var divider={toString(){throw 'left';},toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem swapped : accepted "var divider={toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(stop,divider);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem missing : accepted "var divider={toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem shadow : accepted "var divider={toString(){throw 'left';}}\nvar String={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,String);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem catch_shadow : accepted "var divider={toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(stop){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem other : accepted "var divider={toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(e,'right','observed');}" = false := by kernel_rfl

theorem extra : accepted "var divider={toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');} var leak=0;" = false := by kernel_rfl

theorem call : accepted "var divider={toString(){return side();}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem throw_line : accepted "var divider={toString(){throw\n'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem return_line : accepted "var divider={toString(){return\n'y';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);Test262Error.thrower('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem bypass : accepted "var divider={toString(){throw 'left';}}\nvar stop={valueOf(){throw 'right';}}\nvar recv=new String('xyx'); try {var items=recv.split(divider,stop);other('missing throw');} catch(ex){assert.sameValue(ex,'right','observed');}" = false := by kernel_rfl

theorem undeclared : accepted "let tail={toString(){},valueOf(){throw new Test262Error();}}; assert.throws(Test262Error,()=>{ 'r'.split('a',x); });" = false := by kernel_rfl

end JsProof.Test262.StringSplitOrder.Boundary

#print axioms JsProof.Test262.StringSplitOrder.Boundary.double
#print axioms JsProof.Test262.StringSplitOrder.Boundary.swapped
#print axioms JsProof.Test262.StringSplitOrder.Boundary.missing
#print axioms JsProof.Test262.StringSplitOrder.Boundary.shadow
#print axioms JsProof.Test262.StringSplitOrder.Boundary.catch_shadow
#print axioms JsProof.Test262.StringSplitOrder.Boundary.other
#print axioms JsProof.Test262.StringSplitOrder.Boundary.extra
#print axioms JsProof.Test262.StringSplitOrder.Boundary.call
#print axioms JsProof.Test262.StringSplitOrder.Boundary.throw_line
#print axioms JsProof.Test262.StringSplitOrder.Boundary.return_line
#print axioms JsProof.Test262.StringSplitOrder.Boundary.bypass
#print axioms JsProof.Test262.StringSplitOrder.Boundary.undeclared
