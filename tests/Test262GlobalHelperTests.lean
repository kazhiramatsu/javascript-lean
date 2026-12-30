import Test262GlobalHelper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalHelper.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "verifyProperty(this,'brandNew',{value:undefined,writable:true,enumerable:true,configurable:false,});var brandNew;" = some true := by kernel_rfl
example : inspect "$262.evalScript(\"var brandNew;\");verifyProperty(this,'brandNew',{value:undefined,writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,writable:false,enumerable:false,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:false,enumerable:false,value:0});Object.preventExtensions(this);$262.evalScript(\"var configurable;\");verifyProperty(this,'configurable',{value:0,writable:false,enumerable:false,configurable:true,});$262.evalScript(\"var nonConfigurable;\");verifyProperty(this,'nonConfigurable',{value:0,writable:false,enumerable:false,configurable:false,});" = some true := by kernel_rfl
example : inspect "assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:false,});function brandNew(){}" = some true := by kernel_rfl
example : inspect "$262.evalScript(\"function brandNew(){}\");assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:true,enumerable:true,value:0});Object.preventExtensions(this);$262.evalScript(\"function configurable(){}\");assert.sameValue(typeof configurable,'function');verifyProperty(this,'configurable',{writable:true,enumerable:true,configurable:false,});$262.evalScript(\"function nonConfigurable(){}\");assert.sameValue(typeof nonConfigurable,'function');verifyProperty(this,'nonConfigurable',{writable:true,enumerable:true,configurable:false,});" = some true := by kernel_rfl
example : inspect "verifyProperty(this,'brandNew',{value:0,writable:true,enumerable:true,configurable:false,});var brandNew;" = some false := by kernel_rfl
example : inspect "verifyProperty(this,'brandNew',{value:undefined,writable:false,enumerable:true,configurable:false,});var brandNew;" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:false,configurable:false,});function brandNew(){}" = some false := by kernel_rfl
example : inspect "$262.evalScript(\"function brandNew(){}\");assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:false,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:true,enumerable:true,value:0});Object.preventExtensions(this);$262.evalScript(\"function configurable(){}\");assert.sameValue(typeof configurable,'function');verifyProperty(this,'configurable',{writable:true,enumerable:true,configurable:false,});$262.evalScript(\"function nonConfigurable(){}\");assert.sameValue(typeof nonConfigurable,'function');verifyProperty(this,'nonConfigurable',{writable:true,enumerable:true,configurable:false,});" = some false := by kernel_rfl
example : inspect "$262.evalScript(\"function brandNew(){}\");assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:true,});Object.defineProperty(this,'configurable',{configurable:true,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:true,enumerable:true,value:0});Object.preventExtensions(this);$262.evalScript(\"function configurable(){}\");assert.sameValue(typeof configurable,'function');verifyProperty(this,'configurable',{writable:true,enumerable:true,configurable:false,});$262.evalScript(\"function nonConfigurable(){}\");assert.sameValue(typeof nonConfigurable,'function');verifyProperty(this,'nonConfigurable',{writable:true,enumerable:true,configurable:false,});" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof other,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:false,});function brandNew(){}" = none := by kernel_rfl
example : inspect "verifyProperty(this,'brandNew',{value:undefined,writable:true,enumerable:true,configurable:false,});var renamed;" = none := by kernel_rfl
example : inspect "$262.evalScript(\"var brandNew;\");verifyProperty(this,'brandNew',{value:undefined,writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,writable:false,enumerable:false,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:false,enumerable:false,value:0});Object.preventExtensions(this);$262.evalScript(\"var configurable; touch();\");verifyProperty(this,'configurable',{value:0,writable:false,enumerable:false,configurable:true,});$262.evalScript(\"var nonConfigurable;\");verifyProperty(this,'nonConfigurable',{value:0,writable:false,enumerable:false,configurable:false,});" = none := by kernel_rfl
example : inspect "$262.evalScript(\"function brandNew(){}\");assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:true,enumerable:true,value:0});$262.evalScript(\"function configurable(){}\");assert.sameValue(typeof configurable,'function');verifyProperty(this,'configurable',{writable:true,enumerable:true,configurable:false,});$262.evalScript(\"function nonConfigurable(){}\");assert.sameValue(typeof nonConfigurable,'function');verifyProperty(this,'nonConfigurable',{writable:true,enumerable:true,configurable:false,});" = none := by kernel_rfl
example : inspect "$262.evalScript(\"function brandNew(){return 4;}\");assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:true,enumerable:true,value:0});Object.preventExtensions(this);$262.evalScript(\"function configurable(){}\");assert.sameValue(typeof configurable,'function');verifyProperty(this,'configurable',{writable:true,enumerable:true,configurable:false,});$262.evalScript(\"function nonConfigurable(){}\");assert.sameValue(typeof nonConfigurable,'function');verifyProperty(this,'nonConfigurable',{writable:true,enumerable:true,configurable:false,});" = none := by kernel_rfl
example : inspect "$262.evalScript(\"function brandNew(){}\");assert.sameValue(typeof brandNew,'function');verifyProperty(this,'brandNew',{writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,value:4});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:true,enumerable:true,value:0});Object.preventExtensions(this);$262.evalScript(\"function configurable(){}\");assert.sameValue(typeof configurable,'function');verifyProperty(this,'configurable',{writable:true,enumerable:true,configurable:false,});$262.evalScript(\"function nonConfigurable(){}\");assert.sameValue(typeof nonConfigurable,'function');verifyProperty(this,'nonConfigurable',{writable:true,enumerable:true,configurable:false,});" = none := by kernel_rfl
example : inspect "$262.evalScript(\"var brandNew;\");verifyProperty(this,'brandNew',{value:undefined,writable:true,enumerable:true,configurable:false,});Object.defineProperty(this,'configurable',{configurable:true,writable:false,enumerable:false,value:0});Object.defineProperty(this,'nonConfigurable',{configurable:false,writable:false,enumerable:false,value:0});Object.preventExtensions(this);$262.evalScript(\"var configurable;\");verifyProperty(this,'configurable',{value:0,writable:false,enumerable:false,configurable:true,});$262.evalScript(\"var nonConfigurable;\");verifyProperty(this,'nonConfigurable',{value:0,writable:false,enumerable:false,configurable:false,});var z;" = none := by kernel_rfl

end JsProof.Test262.GlobalHelper.Tests

#print axioms JsProof.Test262.GlobalHelper.Category
#print axioms JsProof.Test262.GlobalHelper.Position
#print axioms JsProof.Test262.GlobalHelper.Position.name
#print axioms JsProof.Test262.GlobalHelper.Position.slot
#print axioms JsProof.Test262.GlobalHelper.Position.id
#print axioms JsProof.Test262.GlobalHelper.typeCheck
#print axioms JsProof.Test262.GlobalHelper.fields
#print axioms JsProof.Test262.GlobalHelper.publish
#print axioms JsProof.Test262.GlobalHelper.value
#print axioms JsProof.Test262.GlobalHelper.slot
#print axioms JsProof.Test262.GlobalHelper.prior
#print axioms JsProof.Test262.GlobalHelper.propertyFields
#print axioms JsProof.Test262.GlobalHelper.insert
#print axioms JsProof.Test262.GlobalHelper.empty
#print axioms JsProof.Test262.GlobalHelper.start
#print axioms JsProof.Test262.GlobalHelper.fresh
#print axioms JsProof.Test262.GlobalHelper.first
#print axioms JsProof.Test262.GlobalHelper.partialSetup
#print axioms JsProof.Test262.GlobalHelper.both
#print axioms JsProof.Test262.GlobalHelper.sealed
#print axioms JsProof.Test262.GlobalHelper.staged
#print axioms JsProof.Test262.GlobalHelper.second
#print axioms JsProof.Test262.GlobalHelper.intermediate
#print axioms JsProof.Test262.GlobalHelper.survivor
#print axioms JsProof.Test262.GlobalHelper.remaining
#print axioms JsProof.Test262.GlobalHelper.third
#print axioms JsProof.Test262.GlobalHelper.final
#print axioms JsProof.Test262.GlobalHelper.before
#print axioms JsProof.Test262.GlobalHelper.bound
#print axioms JsProof.Test262.GlobalHelper.result
#print axioms JsProof.Test262.GlobalHelper.old
#print axioms JsProof.Test262.GlobalHelper.current
#print axioms JsProof.Test262.GlobalHelper.Issued
#print axioms JsProof.Test262.GlobalHelper.issued
#print axioms JsProof.Test262.GlobalHelper.Prepared
#print axioms JsProof.Test262.GlobalHelper.prepared
#print axioms JsProof.Test262.GlobalHelper.Data
#print axioms JsProof.Test262.GlobalHelper.Data.value
#print axioms JsProof.Test262.GlobalHelper.Claim
#print axioms JsProof.Test262.GlobalHelper.requested
#print axioms JsProof.Test262.GlobalHelper.Claim.literal
#print axioms JsProof.Test262.GlobalHelper.afterSlot
#print axioms JsProof.Test262.GlobalHelper.Checked
#print axioms JsProof.Test262.GlobalHelper.checked
#print axioms JsProof.Test262.GlobalHelper.Visit
#print axioms JsProof.Test262.GlobalHelper.visit_iff
#print axioms JsProof.Test262.GlobalHelper.Settled
#print axioms JsProof.Test262.GlobalHelper.settled
#print axioms JsProof.Test262.GlobalHelper.Program
#print axioms JsProof.Test262.GlobalHelper.approved
#print axioms JsProof.Test262.GlobalHelper.completion
#print axioms JsProof.Test262.GlobalHelper.Observed
#print axioms JsProof.Test262.GlobalHelper.evaluated
#print axioms JsProof.Test262.GlobalHelper.lex
#print axioms JsProof.Test262.GlobalHelper.declaration
#print axioms JsProof.Test262.GlobalHelper.assertion
#print axioms JsProof.Test262.GlobalHelper.bit
#print axioms JsProof.Test262.GlobalHelper.data
#print axioms JsProof.Test262.GlobalHelper.verify
#print axioms JsProof.Test262.GlobalHelper.inlineDecl
#print axioms JsProof.Test262.GlobalHelper.fieldsOf
#print axioms JsProof.Test262.GlobalHelper.nested
#print axioms JsProof.Test262.GlobalHelper.grouped
#print axioms JsProof.Test262.GlobalHelper.parse
#print axioms JsProof.Test262.GlobalHelper.Pass
#print axioms JsProof.Test262.GlobalHelper.verified
#print axioms JsProof.Test262.GlobalHelper.Pass.replay
