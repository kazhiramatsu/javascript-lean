import Test262GlobalTop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalTop.Tests

open JsProof.Values


def inspect (mode : Option Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect none "if(delete this!==true)throw new Test262Error(\"self\");" = some true := by kernel_rfl
example : inspect (some false) "var x=17;if(this.x!==17){throw new Test262Error(\"read\");}if(delete this.x!==false){throw new Test262Error(\"erase\");}" = some true := by kernel_rfl
example : inspect (some false) "x=17;if(this.x!==17){throw new Test262Error(\"read\");}if(delete this.x!==true){throw new Test262Error(\"erase\");}" = some true := by kernel_rfl
example : inspect (some true) "assert.throws(ReferenceError,function(){f;});{function f(){} }assert.throws(ReferenceError,function(){f;});" = some true := by kernel_rfl
example : inspect (some true) "assert.throws(ReferenceError,function(){f;});switch(1){case 1:function f(){} }assert.throws(ReferenceError,function(){f;});" = some true := by kernel_rfl
example : inspect (some true) "assert.throws(ReferenceError,function(){f;});switch(1){default:function f(){} }assert.throws(ReferenceError,function(){f;});" = some true := by kernel_rfl
example : inspect none "var callCount=0;Object.defineProperty(this,Symbol.unscopables,{get:function(){callCount+=1;}});this.test262=true;test262;assert.sameValue(callCount,0,\"getter\");" = some true := by kernel_rfl
example : inspect (some true) "var x=17;if(this.x!==17){throw new Test262Error(\"read\");}if(delete this.x!==false){throw new Test262Error(\"erase\");}" = some false := by kernel_rfl
example : inspect (some false) "assert.throws(ReferenceError,function(){f;});{function f(){} }assert.throws(ReferenceError,function(){f;});" = some false := by kernel_rfl
example : inspect none "if(delete this!==false)throw new Test262Error(\"self\");" = some false := by kernel_rfl
example : inspect none "if(delete this!==true)throw\nnew Test262Error(\"self\");" = none := by kernel_rfl
example : inspect (some false) "x=17;if(this.x!==5){throw new Test262Error(\"read\");}if(delete this.x!==true){throw new Test262Error(\"erase\");}" = some false := by kernel_rfl
example : inspect (some false) "var x=17;if(this.x!==17){throw new Test262Error(\"read\");}if(delete this.x!==true){throw new Test262Error(\"erase\");}" = some false := by kernel_rfl
example : inspect (some true) "assert.throws(ReferenceError,function(){f;});switch(1){case 2:function f(){} }assert.throws(ReferenceError,function(){f;});" = none := by kernel_rfl
example : inspect (some true) "assert.throws(ReferenceError,function(){f()});{function f(){} }assert.throws(ReferenceError,function(){f;});" = none := by kernel_rfl
example : inspect none "var callCount=0;Object.defineProperty(this,Symbol.unscopables,{get:function(){callCount+=3;}});this.test262=true;test262;assert.sameValue(callCount,0,\"getter\");" = none := by kernel_rfl
example : inspect none "var callCount=0;Object.defineProperty(this,Symbol.unscopables,{get:function(){callCount+=1;}});this.test262=true;test262;assert.sameValue(callCount,1,\"getter\");" = some false := by kernel_rfl
example : inspect none "var callCount=0;Object.defineProperty(this,Symbol.unscopables,{get:function(){callCount+=1;}});this.test262=true;test262;assert.sameValue(callCount,0,\"getter\");0;" = none := by kernel_rfl

end JsProof.Test262.GlobalTop.Tests

#print axioms JsProof.Test262.GlobalTop.V
#print axioms JsProof.Test262.GlobalTop.Store
#print axioms JsProof.Test262.GlobalTop.blank
#print axioms JsProof.Test262.GlobalTop.rw
#print axioms JsProof.Test262.GlobalTop.own
#print axioms JsProof.Test262.GlobalTop.global
#print axioms JsProof.Test262.GlobalTop.context
#print axioms JsProof.Test262.GlobalTop.absent
#print axioms JsProof.Test262.GlobalTop.missing
#print axioms JsProof.Test262.GlobalTop.delete_this
#print axioms JsProof.Test262.GlobalTop.named
#print axioms JsProof.Test262.GlobalTop.fixed
#print axioms JsProof.Test262.GlobalTop.Initialized
#print axioms JsProof.Test262.GlobalTop.initialized
#print axioms JsProof.Test262.GlobalTop.namedX
#print axioms JsProof.Test262.GlobalTop.Assignment
#print axioms JsProof.Test262.GlobalTop.assignment
#print axioms JsProof.Test262.GlobalTop.count
#print axioms JsProof.Test262.GlobalTop.observedName
#print axioms JsProof.Test262.GlobalTop.ready
#print axioms JsProof.Test262.GlobalTop.getter
#print axioms JsProof.Test262.GlobalTop.installed
#print axioms JsProof.Test262.GlobalTop.val
#print axioms JsProof.Test262.GlobalTop.live
#print axioms JsProof.Test262.GlobalTop.watch
#print axioms JsProof.Test262.GlobalTop.Access
#print axioms JsProof.Test262.GlobalTop.Visibility
#print axioms JsProof.Test262.GlobalTop.visible
#print axioms JsProof.Test262.GlobalTop.only_with
#print axioms JsProof.Test262.GlobalTop.exact_count
#print axioms JsProof.Test262.GlobalTop.Region
#print axioms JsProof.Test262.GlobalTop.enters
#print axioms JsProof.Test262.GlobalTop.afterBefore
#print axioms JsProof.Test262.GlobalTop.afterBlock
#print axioms JsProof.Test262.GlobalTop.scope
#print axioms JsProof.Test262.GlobalTop.restore
#print axioms JsProof.Test262.GlobalTop.Scoped
#print axioms JsProof.Test262.GlobalTop.strictBlock
#print axioms JsProof.Test262.GlobalTop.Program
#print axioms JsProof.Test262.GlobalTop.approved
#print axioms JsProof.Test262.GlobalTop.required
#print axioms JsProof.Test262.GlobalTop.Observed
#print axioms JsProof.Test262.GlobalTop.evaluated
#print axioms JsProof.Test262.GlobalTop.lex
#print axioms JsProof.Test262.GlobalTop.errorBranch
#print axioms JsProof.Test262.GlobalTop.expectedDelete
#print axioms JsProof.Test262.GlobalTop.deleteCheck
#print axioms JsProof.Test262.GlobalTop.globalLookup
#print axioms JsProof.Test262.GlobalTop.checkMissing
#print axioms JsProof.Test262.GlobalTop.innerCheck
#print axioms JsProof.Test262.GlobalTop.parse
#print axioms JsProof.Test262.GlobalTop.Pass
#print axioms JsProof.Test262.GlobalTop.verified
#print axioms JsProof.Test262.GlobalTop.Pass.replay
