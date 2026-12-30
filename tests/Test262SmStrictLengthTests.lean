import Test262SmStrictLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictLength.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = some true := by kernel_rfl
example : inspect true "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = some true := by kernel_rfl
example : inspect false "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),2);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = some false := by kernel_rfl
example : inspect true "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),0);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = some false := by kernel_rfl
example : inspect false "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,7);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = some false := by kernel_rfl
example : inspect true "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,8);" = some false := by kernel_rfl
example : inspect true "function test(makeNonArray){function C(){}C.prototype=[] if(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = none := by kernel_rfl
example : inspect true "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return\nc.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = none := by kernel_rfl
example : inspect false "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype.slice);b.length=3;assert.sameValue(b.length,3);" = none := by kernel_rfl
example : inspect false "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.length=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(false),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = none := by kernel_rfl
example : inspect false "function test(makeNonArray){function C(){}C.prototype=[]\nif(makeNonArray)C.prototype.constructor=C\nvar c=new C();c.push(\"tail\");return c.length}\nassert.sameValue(test(true),1);assert.sameValue(test(true),1);var a=[];a.slowify=7;var b=Object.create(a);b.length=15;assert.sameValue(b.length,15);var b=Object.create(Array.prototype);b.length=3;assert.sameValue(b.length,3);" = none := by kernel_rfl

end JsProof.Test262.SmStrictLength.Tests

#print axioms JsProof.Test262.SmStrictLength.lex
#print axioms JsProof.Test262.SmStrictLength.SetLength
#print axioms JsProof.Test262.SmStrictLength.Program
#print axioms JsProof.Test262.SmStrictLength.probe
#print axioms JsProof.Test262.SmStrictLength.useParent
#print axioms JsProof.Test262.SmStrictLength.parse
#print axioms JsProof.Test262.SmStrictLength.arrayId
#print axioms JsProof.Test262.SmStrictLength.pushId
#print axioms JsProof.Test262.SmStrictLength.ctorId
#print axioms JsProof.Test262.SmStrictLength.parent
#print axioms JsProof.Test262.SmStrictLength.initial
#print axioms JsProof.Test262.SmStrictLength.factory
#print axioms JsProof.Test262.SmStrictLength.read
#print axioms JsProof.Test262.SmStrictLength.Reads
#print axioms JsProof.Test262.SmStrictLength.seen
#print axioms JsProof.Test262.SmStrictLength.assign
#print axioms JsProof.Test262.SmStrictLength.Writes
#print axioms JsProof.Test262.SmStrictLength.assigned
#print axioms JsProof.Test262.SmStrictLength.own
#print axioms JsProof.Test262.SmStrictLength.Own
#print axioms JsProof.Test262.SmStrictLength.descriptor
#print axioms JsProof.Test262.SmStrictLength.emptyChild
#print axioms JsProof.Test262.SmStrictLength.Child
#print axioms JsProof.Test262.SmStrictLength.child
#print axioms JsProof.Test262.SmStrictLength.report
#print axioms JsProof.Test262.SmStrictLength.Image
#print axioms JsProof.Test262.SmStrictLength.reported
#print axioms JsProof.Test262.SmStrictLength.base
#print axioms JsProof.Test262.SmStrictLength.edit
#print axioms JsProof.Test262.SmStrictLength.request
#print axioms JsProof.Test262.SmStrictLength.schedule
#print axioms JsProof.Test262.SmStrictLength.prepared
#print axioms JsProof.Test262.SmStrictLength.push
#print axioms JsProof.Test262.SmStrictLength.Pushed
#print axioms JsProof.Test262.SmStrictLength.pushed
#print axioms JsProof.Test262.SmStrictLength.accepted
#print axioms JsProof.Test262.SmStrictLength.Pushed.order
#print axioms JsProof.Test262.SmStrictLength.body
#print axioms JsProof.Test262.SmStrictLength.optional
#print axioms JsProof.Test262.SmStrictLength.Changed
#print axioms JsProof.Test262.SmStrictLength.changed
#print axioms JsProof.Test262.SmStrictLength.construct
#print axioms JsProof.Test262.SmStrictLength.Made
#print axioms JsProof.Test262.SmStrictLength.constructed
#print axioms JsProof.Test262.SmStrictLength.run
#print axioms JsProof.Test262.SmStrictLength.Tested
#print axioms JsProof.Test262.SmStrictLength.tested
#print axioms JsProof.Test262.SmStrictLength.descriptorOps
#print axioms JsProof.Test262.SmStrictLength.direct
#print axioms JsProof.Test262.SmStrictLength.Direct
#print axioms JsProof.Test262.SmStrictLength.written
#print axioms JsProof.Test262.SmStrictLength.perform
#print axioms JsProof.Test262.SmStrictLength.Executed
#print axioms JsProof.Test262.SmStrictLength.executed
#print axioms JsProof.Test262.SmStrictLength.approved
#print axioms JsProof.Test262.SmStrictLength.Runs
#print axioms JsProof.Test262.SmStrictLength.approved_iff
#print axioms JsProof.Test262.SmStrictLength.Pass
#print axioms JsProof.Test262.SmStrictLength.verified
#print axioms JsProof.Test262.SmStrictLength.both
#print axioms JsProof.Test262.SmStrictLength.Pass.replay
