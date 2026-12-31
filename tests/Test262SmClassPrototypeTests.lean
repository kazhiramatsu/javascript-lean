import Test262SmClassPrototype
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassPrototype.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : (SmClassPrototype.Observed ⟨false,false,false,true⟩ ⟨true,true,false⟩ second (p₁+1) ((observe ⟨false,false,false,true⟩ ⟨true,true,false⟩ second (p₁+1)).getD second)) := by
  apply observe_iff.mp
  kernel_rfl

example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['prototype'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some true := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:true,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['prototype'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some false := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,true);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['prototype'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some false := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some false := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['prototype'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get prototype(){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some false := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['prototype'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some false := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set ['p'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = some false := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()\n=>eval(`\nclass a { constructor(){}; static set ['prototype'](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = none := by kernel_rfl
example : inspect "class a{constructor(){}}\nlet b=class{constructor(){}};\nfor(let test of [a,b]){var protoDesc=Object.getOwnPropertyDescriptor(test,'prototype');assert.sameValue(protoDesc.writable,false);\nassert.sameValue(protoDesc.configurable,false);\nassert.sameValue(protoDesc.enumerable,false);\nvar prototype=protoDesc.value;assert.sameValue(typeof prototype,'object');\nassert.sameValue(Object.getPrototypeOf(prototype),Object.prototype);\nassert.sameValue(Object.isExtensible(prototype),true);\nvar desiredPrototype={};Object.defineProperty(desiredPrototype,'constructor',{writable:false,configurable:true,enumerable:false,value:test});assert.deepEqual(prototype,desiredPrototype);}\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static set [${'prototype'}](x){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static ['prototype'](){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static get ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static set ['prototype'](x){} })\n`));\nassert.throws(TypeError,()=>eval(`\nclass a { constructor(){}; static ['prototype'](){} }\n`));\nassert.throws(TypeError,()=>eval(`\n(class a { constructor(){}; static get ['prototype'](){} })\n`));\n" = none := by kernel_rfl

end JsProof.Test262.SmClassPrototype.Tests

#print axioms JsProof.Test262.SmClassPrototype.same
#print axioms JsProof.Test262.SmClassPrototype.endCheck
#print axioms JsProof.Test262.SmClassPrototype.throws
#print axioms JsProof.Test262.SmClassPrototype.template
#print axioms JsProof.Test262.SmClassPrototype.piece
#print axioms JsProof.Test262.SmClassPrototype.scheme
#print axioms JsProof.Test262.SmClassPrototype.lex
#print axioms JsProof.Test262.SmClassPrototype.Goal
#print axioms JsProof.Test262.SmClassPrototype.Data
#print axioms JsProof.Test262.SmClassPrototype.Program
#print axioms JsProof.Test262.SmClassPrototype.classBody
#print axioms JsProof.Test262.SmClassPrototype.opening
#print axioms JsProof.Test262.SmClassPrototype.descriptorTest
#print axioms JsProof.Test262.SmClassPrototype.rhs
#print axioms JsProof.Test262.SmClassPrototype.testObject
#print axioms JsProof.Test262.SmClassPrototype.desired
#print axioms JsProof.Test262.SmClassPrototype.field
#print axioms JsProof.Test262.SmClassPrototype.closing
#print axioms JsProof.Test262.SmClassPrototype.attempts
#print axioms JsProof.Test262.SmClassPrototype.parse
#print axioms JsProof.Test262.SmClassPrototype.Change
#print axioms JsProof.Test262.SmClassPrototype.Trial
#print axioms JsProof.Test262.SmClassPrototype.trial
#print axioms JsProof.Test262.SmClassPrototype.decode
#print axioms JsProof.Test262.SmClassPrototype.Parsed
#print axioms JsProof.Test262.SmClassPrototype.decode_iff
#print axioms JsProof.Test262.SmClassPrototype.tag
#print axioms JsProof.Test262.SmClassPrototype.plain
#print axioms JsProof.Test262.SmClassPrototype.Plain
#print axioms JsProof.Test262.SmClassPrototype.plain_iff
#print axioms JsProof.Test262.SmClassPrototype.fields
#print axioms JsProof.Test262.SmClassPrototype.Fields
#print axioms JsProof.Test262.SmClassPrototype.fields_iff
#print axioms JsProof.Test262.SmClassPrototype.deep
#print axioms JsProof.Test262.SmClassPrototype.Keys
#print axioms JsProof.Test262.SmClassPrototype.Deep
#print axioms JsProof.Test262.SmClassPrototype.deep_iff
#print axioms JsProof.Test262.SmClassPrototype.Visible
#print axioms JsProof.Test262.SmClassPrototype.Fields.pair
#print axioms JsProof.Test262.SmClassPrototype.Deep.exact
#print axioms JsProof.Test262.SmClassPrototype.verify
#print axioms JsProof.Test262.SmClassPrototype.verify_iff
#print axioms JsProof.Test262.SmClassPrototype.snapshot
#print axioms JsProof.Test262.SmClassPrototype.Inspected
#print axioms JsProof.Test262.SmClassPrototype.snapshot_iff
#print axioms JsProof.Test262.SmClassPrototype.same_read
#print axioms JsProof.Test262.SmClassPrototype.Inspected.actual
#print axioms JsProof.Test262.SmClassPrototype.literal
#print axioms JsProof.Test262.SmClassPrototype.support
#print axioms JsProof.Test262.SmClassPrototype.requested
#print axioms JsProof.Test262.SmClassPrototype.desiredHeap
#print axioms JsProof.Test262.SmClassPrototype.create
#print axioms JsProof.Test262.SmClassPrototype.Created
#print axioms JsProof.Test262.SmClassPrototype.create_iff
#print axioms JsProof.Test262.SmClassPrototype.Created.defined
#print axioms JsProof.Test262.SmClassPrototype.observe
#print axioms JsProof.Test262.SmClassPrototype.Observed
#print axioms JsProof.Test262.SmClassPrototype.observe_iff
#print axioms JsProof.Test262.SmClassPrototype.World
#print axioms JsProof.Test262.SmClassPrototype.method
#print axioms JsProof.Test262.SmClassPrototype.Body
#print axioms JsProof.Test262.SmClassPrototype.Specification
#print axioms JsProof.Test262.SmClassPrototype.visit
#print axioms JsProof.Test262.SmClassPrototype.Visited
#print axioms JsProof.Test262.SmClassPrototype.visit_iff
#print axioms JsProof.Test262.SmClassPrototype.Visited.last
#print axioms JsProof.Test262.SmClassPrototype.loop
#print axioms JsProof.Test262.SmClassPrototype.Loop
#print axioms JsProof.Test262.SmClassPrototype.loop_iff
#print axioms JsProof.Test262.SmClassPrototype.Change.kind
#print axioms JsProof.Test262.SmClassPrototype.Trial.member
#print axioms JsProof.Test262.SmClassPrototype.Trial.before
#print axioms JsProof.Test262.SmClassPrototype.Trial.attempt
#print axioms JsProof.Test262.SmClassPrototype.Trial.absent
#print axioms JsProof.Test262.SmClassPrototype.Trial.refusal
#print axioms JsProof.Test262.SmClassPrototype.Trial.refused
#print axioms JsProof.Test262.SmClassPrototype.Trial.locked
#print axioms JsProof.Test262.SmClassPrototype.State
#print axioms JsProof.Test262.SmClassPrototype.State.advance
#print axioms JsProof.Test262.SmClassPrototype.execute
#print axioms JsProof.Test262.SmClassPrototype.Caught
#print axioms JsProof.Test262.SmClassPrototype.execute_iff
#print axioms JsProof.Test262.SmClassPrototype.Caught.first
#print axioms JsProof.Test262.SmClassPrototype.first
#print axioms JsProof.Test262.SmClassPrototype.second
#print axioms JsProof.Test262.SmClassPrototype.p₁
#print axioms JsProof.Test262.SmClassPrototype.p₂
#print axioms JsProof.Test262.SmClassPrototype.classes
#print axioms JsProof.Test262.SmClassPrototype.known
#print axioms JsProof.Test262.SmClassPrototype.run
#print axioms JsProof.Test262.SmClassPrototype.Ran
#print axioms JsProof.Test262.SmClassPrototype.run_iff
#print axioms JsProof.Test262.SmClassPrototype.approved
#print axioms JsProof.Test262.SmClassPrototype.Runs
#print axioms JsProof.Test262.SmClassPrototype.approved_iff
#print axioms JsProof.Test262.SmClassPrototype.Pass
#print axioms JsProof.Test262.SmClassPrototype.verified
#print axioms JsProof.Test262.SmClassPrototype.Pass.replay
