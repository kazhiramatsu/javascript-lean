import Test262ErrorRenderFamily
import Test262ErrorRender
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErrorRender.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : ownsData initial 1 = false := by kernel_rfl
example : ownsData second 5 = true := by kernel_rfl
example : ownsData second 6 = true := by kernel_rfl
example : (make 1 none).own Objects.ErrorText.messageKey = none := by kernel_rfl
example : (make 1 (some [])).own Objects.ErrorText.messageKey = some (.data (text []) true false true) := by kernel_rfl

example : inspect "var errObj=new Error(\"B\");errObj.name=\"A\";assert.sameValue(errObj.toString(),\"A: B\",\"message\");" = some true := by kernel_rfl
example : inspect "var errObj=new Error();assert.sameValue(errObj.toString(),\"Error\",\"message\");" = some true := by kernel_rfl
example : inspect "var errObj=new Error(\"\");errObj.name=\"\";assert.sameValue(errObj.toString(),\"\",\"message\");" = some true := by kernel_rfl
example : inspect "var errObj=new Error(\"body\");errObj.name=\"\";assert.sameValue(errObj.toString(),\"body\",\"message\");" = some true := by kernel_rfl
example : inspect "var errObj=new Error();errObj.name=\"X\";assert.sameValue(errObj.toString(),\"X\",\"message\");" = some true := by kernel_rfl
example : inspect "var errObj=new Error('');errObj.name='E';if(errObj.name!==\"E\"){throw new Test262Error('bad'+errObj.name);}if(errObj.toString()!==\"E\"){throw new Test262Error('bad'+errObj.toString());}" = some true := by kernel_rfl
example : inspect "assert.notSameValue(new Error(\"x\").toString(),undefined,\"defined\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(Error.prototype.toString.call({}),\"Error\");assert.sameValue(Error.prototype.toString.call({message:\"B\"}),\"Error: B\");assert.sameValue(Error.prototype.toString.call({name:\"A\",message:\"B\"}),\"A: B\");assert.sameValue(Error.prototype.toString.call({name:\"\",message:\"B\"}),\"B\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(Error().toString(),\"Error\",\"first\"); Error.prototype.toString=Object.prototype.toString; assert.sameValue(Error().toString(),\"[object Error]\",\"tag\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(new Error().toString(),\"Error\",\"first\"); Error.prototype.toString=Object.prototype.toString; assert.sameValue(new Error().toString(),\"[object Error]\",\"tag\");" = some true := by kernel_rfl
example : inspect "Object.defineProperty(Error.prototype,Symbol.toStringTag,{value:null,});assert.sameValue(Object.prototype.toString.call(Error.prototype),\"[object Object]\");" = some true := by kernel_rfl
example : inspect "var errObj=new Error(\"B\");errObj.name=\"A\";assert.sameValue(errObj.toString(),\"A:B\",\"message\");" = some false := by kernel_rfl
example : inspect "var errObj=new Error();errObj.name=\"\";assert.sameValue(errObj.toString(),\"Error\",\"message\");" = some false := by kernel_rfl
example : inspect "var errObj=new Error('');errObj.name='E';if(errObj.name!==\"\"){throw new Test262Error('bad'+errObj.name);}if(errObj.toString()!==\"E\"){throw new Test262Error('bad'+errObj.toString());}" = some false := by kernel_rfl
example : inspect "assert.sameValue(Error.prototype.toString.call({}),\"Error\");assert.sameValue(Error.prototype.toString.call({message:\"B\"}),\"Error: B\");assert.sameValue(Error.prototype.toString.call({name:\"A\",message:\"B\"}),\"A\");assert.sameValue(Error.prototype.toString.call({name:\"\",message:\"B\"}),\"B\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(Error().toString(),\"Error\",\"first\"); Error.prototype.toString=Object.prototype.toString; assert.sameValue(Error().toString(),\"[object Object]\",\"tag\");" = some false := by kernel_rfl
example : inspect "Object.defineProperty(Error.prototype,Symbol.toStringTag,{value:null,});assert.sameValue(Object.prototype.toString.call(Error.prototype),\"[object Error]\");" = some false := by kernel_rfl
example : inspect "var errObj=new Error(\"B\");errObj.message=\"A\";assert.sameValue(errObj.toString(),\"A: B\",\"message\");" = none := by kernel_rfl
example : inspect "var errObj=new Error('');errObj.name='E';if(errObj.name!==\"E\"){throw\nnew Test262Error('bad'+errObj.name);}if(errObj.toString()!==\"E\"){throw new Test262Error('bad'+errObj.toString());}" = none := by kernel_rfl
example : inspect "assert.sameValue(Error.prototype.toString.call({}),\"Error\");assert.sameValue(Error.prototype.toString.call({message:\"B\"}),\"Error: B\");assert.sameValue(Error.prototype.toString.call({name:\"A\",message:\"B\"}),\"A: B\");assert.sameValue(Error.prototype.toString.call({name:\"\",message:\"B\"}),\"B\");x();" = none := by kernel_rfl
example : inspect "assert.sameValue(Error().toString(),\"Error\",\"first\"); Error.prototype.toString=Function.prototype.toString; assert.sameValue(Error().toString(),\"[object Error]\",\"tag\");" = none := by kernel_rfl
example : inspect "Object.defineProperty(Error.prototype,Symbol.toStringTag,{value:'Override',});assert.sameValue(Object.prototype.toString.call(Error.prototype),\"[object Object]\");" = none := by kernel_rfl
example : inspect "assert.notSameValue(new Error(\"x\").toString(),null,\"defined\");" = none := by kernel_rfl
example : inspect "assert.sameValue(Error.prototype.toString.call({name:\"a\",name:\"b\"}),\"b\");" = none := by kernel_rfl
example : inspect "var errObj=new Error(\"\\uDC00\");errObj.name=\"\\uD800\";assert.sameValue(errObj.toString(),\"\\uD800: \\uDC00\",\"message\");" = some true := by kernel_rfl

end JsProof.Test262.ErrorRender.Tests

#print axioms JsProof.Test262.ErrorRender.V
#print axioms JsProof.Test262.ErrorRender.Store
#print axioms JsProof.Test262.ErrorRender.text
#print axioms JsProof.Test262.ErrorRender.objectPrototype
#print axioms JsProof.Test262.ErrorRender.errorPrototype
#print axioms JsProof.Test262.ErrorRender.errorConstructor
#print axioms JsProof.Test262.ErrorRender.initial
#print axioms JsProof.Test262.ErrorRender.make
#print axioms JsProof.Test262.ErrorRender.allocate
#print axioms JsProof.Test262.ErrorRender.create
#print axioms JsProof.Test262.ErrorRender.ownsData
#print axioms JsProof.Test262.ErrorRender.same_allocation
#print axioms JsProof.Test262.ErrorRender.created
#print axioms JsProof.Test262.ErrorRender.tags
#print axioms JsProof.Test262.ErrorRender.noGetters
#print axioms JsProof.Test262.ErrorRender.ops
#print axioms JsProof.Test262.ErrorRender.text_field
#print axioms JsProof.Test262.ErrorRender.well
#print axioms JsProof.Test262.ErrorRender.reaches
#print axioms JsProof.Test262.ErrorRender.joined
#print axioms JsProof.Test262.ErrorRender.Input
#print axioms JsProof.Test262.ErrorRender.Input.title
#print axioms JsProof.Test262.ErrorRender.Input.body
#print axioms JsProof.Test262.ErrorRender.Input.answer
#print axioms JsProof.Test262.ErrorRender.Input.valid
#print axioms JsProof.Test262.ErrorRender.Input.fresh
#print axioms JsProof.Test262.ErrorRender.Input.ready
#print axioms JsProof.Test262.ErrorRender.Changed
#print axioms JsProof.Test262.ErrorRender.assigned
#print axioms JsProof.Test262.ErrorRender.made
#print axioms JsProof.Test262.ErrorRender.read_title
#print axioms JsProof.Test262.ErrorRender.read_body
#print axioms JsProof.Test262.ErrorRender.inherited
#print axioms JsProof.Test262.ErrorRender.normal
#print axioms JsProof.Test262.ErrorRender.insert
#print axioms JsProof.Test262.ErrorRender.literal
#print axioms JsProof.Test262.ErrorRender.literal_name
#print axioms JsProof.Test262.ErrorRender.literal_message
#print axioms JsProof.Test262.ErrorRender.literal_proto
#print axioms JsProof.Test262.ErrorRender.Prototypes
#print axioms JsProof.Test262.ErrorRender.Prototypes.preserve
#print axioms JsProof.Test262.ErrorRender.field
#print axioms JsProof.Test262.ErrorRender.Assertion
#print axioms JsProof.Test262.ErrorRender.Assertion.ok
#print axioms JsProof.Test262.ErrorRender.Checked
#print axioms JsProof.Test262.ErrorRender.checked
#print axioms JsProof.Test262.ErrorRender.Sequence
#print axioms JsProof.Test262.ErrorRender.all
#print axioms JsProof.Test262.ErrorRender.visited
#print axioms JsProof.Test262.ErrorRender.Sequence.growth
#print axioms JsProof.Test262.ErrorRender.blank
#print axioms JsProof.Test262.ErrorRender.first
#print axioms JsProof.Test262.ErrorRender.replacedPrototype
#print axioms JsProof.Test262.ErrorRender.changed
#print axioms JsProof.Test262.ErrorRender.second
#print axioms JsProof.Test262.ErrorRender.RenderedTwice
#print axioms JsProof.Test262.ErrorRender.switched
#print axioms JsProof.Test262.ErrorRender.nullTag
#print axioms JsProof.Test262.ErrorRender.fields
#print axioms JsProof.Test262.ErrorRender.tagged
#print axioms JsProof.Test262.ErrorRender.no_error_data
#print axioms JsProof.Test262.ErrorRender.Claim
#print axioms JsProof.Test262.ErrorRender.Claim.agrees
#print axioms JsProof.Test262.ErrorRender.Program
#print axioms JsProof.Test262.ErrorRender.approved
#print axioms JsProof.Test262.ErrorRender.Invoked
#print axioms JsProof.Test262.ErrorRender.invoked
#print axioms JsProof.Test262.ErrorRender.Observed
#print axioms JsProof.Test262.ErrorRender.approved_iff
#print axioms JsProof.Test262.ErrorRender.lex
#print axioms JsProof.Test262.ErrorRender.readName
#print axioms JsProof.Test262.ErrorRender.showText
#print axioms JsProof.Test262.ErrorRender.render
#print axioms JsProof.Test262.ErrorRender.messageArg
#print axioms JsProof.Test262.ErrorRender.assign
#print axioms JsProof.Test262.ErrorRender.check
#print axioms JsProof.Test262.ErrorRender.named
#print axioms JsProof.Test262.ErrorRender.direct
#print axioms JsProof.Test262.ErrorRender.input
#print axioms JsProof.Test262.ErrorRender.method
#print axioms JsProof.Test262.ErrorRender.generic
#print axioms JsProof.Test262.ErrorRender.constructedText
#print axioms JsProof.Test262.ErrorRender.switching
#print axioms JsProof.Test262.ErrorRender.prototype
#print axioms JsProof.Test262.ErrorRender.parse
#print axioms JsProof.Test262.ErrorRender.Pass
#print axioms JsProof.Test262.ErrorRender.verified
#print axioms JsProof.Test262.ErrorRender.Pass.replay
#print axioms JsProof.Test262.ErrorRender.Pass.calls
#print axioms JsProof.Test262.ErrorRender.family_object
#print axioms JsProof.Test262.ErrorRender.family_build
