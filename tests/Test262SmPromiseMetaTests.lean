import Test262SmPromiseMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmPromiseMeta.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(Object.keys(Promise).length,0);/* enumerable strings */assert.sameValue(Object.keys(Promise.prototype).length,0);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Object.keys(Promise).length,1);/* enumerable strings */assert.sameValue(Object.keys(Promise.prototype).length,0);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Object.keys(Promise).length,0);/* enumerable strings */assert.sameValue(Object.keys(Promise.then).length,0);" = none := by kernel_rfl
example : inspect "assert.sameValue(Promise[Symbol.species],Promise);let prop=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(\"get\" in prop,true);assert.sameValue(typeof prop.get,\"function\");assert.sameValue(\"set\" in prop,true);assert.sameValue(prop.set,undefined);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Promise[Symbol.species],Promise);let prop=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(\"get\" in prop,true);assert.sameValue(typeof prop.get,\"function\");assert.sameValue(\"set\" in prop,false);assert.sameValue(prop.set,undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Promise[Symbol.species],Promise);let prop=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(\"get\" in prop,true);assert.sameValue(typeof prop.get,\"object\");assert.sameValue(\"set\" in prop,true);assert.sameValue(prop.set,undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Promise[Symbol.species],Promise);let prop=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(\"get\" in prop,true);assert.sameValue(typeof prop.get,\"function\");assert.sameValue(\"set\" in prop,true);assert.sameValue(prop.set,null);" = some false := by kernel_rfl
example : inspect "assert.sameValue(Promise[Symbol.species],Promise);let prop=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(\"get\" in prop,true);assert.sameValue(typeof prop.set,\"function\");assert.sameValue(\"set\" in prop,true);assert.sameValue(prop.set,undefined);" = none := by kernel_rfl
example : inspect "assert.sameValue(Promise[Symbol.species],Promise);let prop=Object.getOwnPropertyDescriptor(Promise,Symbol.species);assert.sameValue(\"get\" in prop,true);assert.sameValue(typeof prop.get,\"function\");assert.sameValue(\"set\" in prop,true);assert.sameValue(prop.set,undefined);void 0;" = none := by kernel_rfl

end JsProof.Test262.SmPromiseMeta.Tests

#print axioms JsProof.Test262.SmPromiseMeta.constructorObject
#print axioms JsProof.Test262.SmPromiseMeta.world
#print axioms JsProof.Test262.SmPromiseMeta.arrayPrototype
#print axioms JsProof.Test262.SmPromiseMeta.anchors
#print axioms JsProof.Test262.SmPromiseMeta.no_enumerable
#print axioms JsProof.Test262.SmPromiseMeta.species
#print axioms JsProof.Test262.SmPromiseMeta.arrays
#print axioms JsProof.Test262.SmPromiseMeta.enumeration
#print axioms JsProof.Test262.SmPromiseMeta.EmptyKeys
#print axioms JsProof.Test262.SmPromiseMeta.empty_keys
#print axioms JsProof.Test262.SmPromiseMeta.both_lists
#print axioms JsProof.Test262.SmPromiseMeta.FieldRead
#print axioms JsProof.Test262.SmPromiseMeta.field
#print axioms JsProof.Test262.SmPromiseMeta.Observation
#print axioms JsProof.Test262.SmPromiseMeta.observe
#print axioms JsProof.Test262.SmPromiseMeta.Program
#print axioms JsProof.Test262.SmPromiseMeta.approved
#print axioms JsProof.Test262.SmPromiseMeta.Runs
#print axioms JsProof.Test262.SmPromiseMeta.approved_iff
#print axioms JsProof.Test262.SmPromiseMeta.lex
#print axioms JsProof.Test262.SmPromiseMeta.same
#print axioms JsProof.Test262.SmPromiseMeta.keys
#print axioms JsProof.Test262.SmPromiseMeta.length
#print axioms JsProof.Test262.SmPromiseMeta.symbol
#print axioms JsProof.Test262.SmPromiseMeta.tailTokens
#print axioms JsProof.Test262.SmPromiseMeta.parse
#print axioms JsProof.Test262.SmPromiseMeta.Pass
#print axioms JsProof.Test262.SmPromiseMeta.verified
#print axioms JsProof.Test262.SmPromiseMeta.Pass.replay
