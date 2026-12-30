import Test262SmSuperOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmSuperOrder.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def sample : Program := ⟨"parent","left","UserFault","right","raise"⟩
example : approved {sample with switched:=sample.guarded} = false := by kernel_rfl
example : check 6 (.object 16) (raised sample) = none := (without_throw _).2
example : (moved sample).node 9 = (first sample).node 9 := (switched _).stable
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()=>new following());" = some true := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new ordinary();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw\nnew Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(ordinary,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function stop(){}\nclass following extends ordinary{constructor(){function stop(){throw new stop();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(stop,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(TypeError,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.cos);assert.throws(Tag,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super();}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nnew initial();function Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()\n=>new following());" = none := by kernel_rfl
example : inspect "function ordinary(){}class initial extends ordinary{constructor(){super(Object.setPrototypeOf(initial,null));}}\nfunction Tag(){}\nclass following extends ordinary{constructor(){function stop(){throw new Tag();}super(stop());}}\nObject.setPrototypeOf(following,Math.sin);assert.throws(Tag,()=>new following());" = none := by kernel_rfl

end JsProof.Test262.SmSuperOrder.Tests

#print axioms JsProof.Test262.SmSuperOrder.lex
#print axioms JsProof.Test262.SmSuperOrder.scheme
#print axioms JsProof.Test262.SmSuperOrder.piece
#print axioms JsProof.Test262.SmSuperOrder.Program
#print axioms JsProof.Test262.SmSuperOrder.fresh
#print axioms JsProof.Test262.SmSuperOrder.name
#print axioms JsProof.Test262.SmSuperOrder.declaration
#print axioms JsProof.Test262.SmSuperOrder.header
#print axioms JsProof.Test262.SmSuperOrder.parse
#print axioms JsProof.Test262.SmSuperOrder.plan
#print axioms JsProof.Test262.SmSuperOrder.declared
#print axioms JsProof.Test262.SmSuperOrder.first
#print axioms JsProof.Test262.SmSuperOrder.move
#print axioms JsProof.Test262.SmSuperOrder.moved
#print axioms JsProof.Test262.SmSuperOrder.after
#print axioms JsProof.Test262.SmSuperOrder.captured
#print axioms JsProof.Test262.SmSuperOrder.Switch
#print axioms JsProof.Test262.SmSuperOrder.switched
#print axioms JsProof.Test262.SmSuperOrder.second
#print axioms JsProof.Test262.SmSuperOrder.changed
#print axioms JsProof.Test262.SmSuperOrder.localFn
#print axioms JsProof.Test262.SmSuperOrder.raised
#print axioms JsProof.Test262.SmSuperOrder.throwing
#print axioms JsProof.Test262.SmSuperOrder.evaluate
#print axioms JsProof.Test262.SmSuperOrder.check
#print axioms JsProof.Test262.SmSuperOrder.interrupts
#print axioms JsProof.Test262.SmSuperOrder.Thrown
#print axioms JsProof.Test262.SmSuperOrder.inherited
#print axioms JsProof.Test262.SmSuperOrder.matched
#print axioms JsProof.Test262.SmSuperOrder.custom
#print axioms JsProof.Test262.SmSuperOrder.changed_ok
#print axioms JsProof.Test262.SmSuperOrder.actual_heritage
#print axioms JsProof.Test262.SmSuperOrder.new_identity
#print axioms JsProof.Test262.SmSuperOrder.user_function
#print axioms JsProof.Test262.SmSuperOrder.before_validation
#print axioms JsProof.Test262.SmSuperOrder.without_throw
#print axioms JsProof.Test262.SmSuperOrder.approved
#print axioms JsProof.Test262.SmSuperOrder.Runs
#print axioms JsProof.Test262.SmSuperOrder.approved_iff
#print axioms JsProof.Test262.SmSuperOrder.Pass
#print axioms JsProof.Test262.SmSuperOrder.verified
#print axioms JsProof.Test262.SmSuperOrder.Pass.replay
