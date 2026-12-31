import Test262SmTypedOwn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedOwn.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def fixture (a b : Nat) : Program :=
  ⟨true,true,true,true,GeneratorMeta.ascii "BYTES_PER_ELEMENT",GeneratorMeta.ascii "constructor",a,b⟩

example : approved (fixture 6 2) = true := by kernel_rfl
example : approved (fixture 6 6) = false := by kernel_rfl
example : approved (fixture 2 2) = false := by kernel_rfl
example : approved {(fixture 6 2) with subarray := false} = false := by kernel_rfl
example : approved {(fixture 6 2) with first := GeneratorMeta.ascii "length"} = false := by kernel_rfl
example : special ⟨.uint8,true⟩ = false ∧ special ⟨.uint8,false⟩ = true := ⟨rfl,rfl⟩
example : ¬Traversed false true := fun ok => by cases (traced_iff.mp ok).1
example : ¬Traversed true false := fun ok => by cases (traced_iff.mp ok).2
example : search .set [⟨.word "x",false⟩] = none := by kernel_rfl

example : inspect "/* own keys */ var TypedArray=Object.getPrototypeOf(Int8Array);\nassert.sameValue(TypedArray!==Function.prototype,true,'different');\nassert.sameValue(Object.getPrototypeOf(TypedArray),Function.prototype,'parent');\nassert.sameValue(TypedArray.prototype.constructor,TypedArray,'cycle');\nvar typedArrayProps=Object.getOwnPropertyNames(TypedArray.prototype);\nassert.sameValue(typedArrayProps.indexOf('copyWithin')>=0,true);\nassert.sameValue(typedArrayProps.indexOf('subarray')>=0,true);\nassert.sameValue(typedArrayProps.indexOf('set')>=0,true);\n// frozen descriptor fields\nanyTypedArrayConstructors.forEach(function(ctor){\nassert.sameValue(Object.getPrototypeOf(ctor),TypedArray);var proto=ctor.prototype;\nvar props=Object.getOwnPropertyNames(proto).sort();\nassert.sameValue(props[0],'BYTES_PER_ELEMENT');assert.sameValue(props[1],'constructor');\nif(ctor===Uint8Array){assert.sameValue(props.length,6);}else{assert.sameValue(props.length,2);}\nassert.sameValue(Object.getPrototypeOf(proto),TypedArray.prototype,'common');\n});" = some true := by kernel_rfl
example : inspect "var TypedArray=Object.getPrototypeOf(Int8Array);assert.sameValue(TypedArray!=Function.prototype,true,'bad');" = none := by kernel_rfl

end JsProof.Test262.SmTypedOwn.Tests

#print axioms JsProof.Test262.SmTypedOwn.V
#print axioms JsProof.Test262.SmTypedOwn.byText
#print axioms JsProof.Test262.SmTypedOwn.Forward
#print axioms JsProof.Test262.SmTypedOwn.injective
#print axioms JsProof.Test262.SmTypedOwn.Forward.agree
#print axioms JsProof.Test262.SmTypedOwn.agree
#print axioms JsProof.Test262.SmTypedOwn.value_at
#print axioms JsProof.Test262.SmTypedOwn.forward
#print axioms JsProof.Test262.SmTypedOwn.ready
#print axioms JsProof.Test262.SmTypedOwn.independent
#print axioms JsProof.Test262.SmTypedOwn.standard
#print axioms JsProof.Test262.SmTypedOwn.request
#print axioms JsProof.Test262.SmTypedOwn.collected
#print axioms JsProof.Test262.SmTypedOwn.Reordered
#print axioms JsProof.Test262.SmTypedOwn.sort_names
#print axioms JsProof.Test262.SmTypedOwn.project
#print axioms JsProof.Test262.SmTypedOwn.parent
#print axioms JsProof.Test262.SmTypedOwn.Query
#print axioms JsProof.Test262.SmTypedOwn.Query.entry
#print axioms JsProof.Test262.SmTypedOwn.Query.units
#print axioms JsProof.Test262.SmTypedOwn.Has
#print axioms JsProof.Test262.SmTypedOwn.available
#print axioms JsProof.Test262.SmTypedOwn.Found
#print axioms JsProof.Test262.SmTypedOwn.observed
#print axioms JsProof.Test262.SmTypedOwn.Scanned
#print axioms JsProof.Test262.SmTypedOwn.scanned
#print axioms JsProof.Test262.SmTypedOwn.seed
#print axioms JsProof.Test262.SmTypedOwn.base
#print axioms JsProof.Test262.SmTypedOwn.Start
#print axioms JsProof.Test262.SmTypedOwn.begun
#print axioms JsProof.Test262.SmTypedOwn.nativeByte
#print axioms JsProof.Test262.SmTypedOwn.special
#print axioms JsProof.Test262.SmTypedOwn.special_iff
#print axioms JsProof.Test262.SmTypedOwn.same_name
#print axioms JsProof.Test262.SmTypedOwn.extraMethods
#print axioms JsProof.Test262.SmTypedOwn.extend
#print axioms JsProof.Test262.SmTypedOwn.byteKeys
#print axioms JsProof.Test262.SmTypedOwn.alphabet
#print axioms JsProof.Test262.SmTypedOwn.child
#print axioms JsProof.Test262.SmTypedOwn.keys
#print axioms JsProof.Test262.SmTypedOwn.visible
#print axioms JsProof.Test262.SmTypedOwn.noInherited
#print axioms JsProof.Test262.SmTypedOwn.sortedKeys
#print axioms JsProof.Test262.SmTypedOwn.CheckedChild
#print axioms JsProof.Test262.SmTypedOwn.orderedChild
#print axioms JsProof.Test262.SmTypedOwn.amount
#print axioms JsProof.Test262.SmTypedOwn.cells
#print axioms JsProof.Test262.SmTypedOwn.all
#print axioms JsProof.Test262.SmTypedOwn.byte
#print axioms JsProof.Test262.SmTypedOwn.enabled
#print axioms JsProof.Test262.SmTypedOwn.visit
#print axioms JsProof.Test262.SmTypedOwn.task
#print axioms JsProof.Test262.SmTypedOwn.returned
#print axioms JsProof.Test262.SmTypedOwn.exactLength
#print axioms JsProof.Test262.SmTypedOwn.executed
#print axioms JsProof.Test262.SmTypedOwn.Traversed
#print axioms JsProof.Test262.SmTypedOwn.traced
#print axioms JsProof.Test262.SmTypedOwn.traced_iff
#print axioms JsProof.Test262.SmTypedOwn.piece
#print axioms JsProof.Test262.SmTypedOwn.scheme
#print axioms JsProof.Test262.SmTypedOwn.lex
#print axioms JsProof.Test262.SmTypedOwn.Program
#print axioms JsProof.Test262.SmTypedOwn.assertion
#print axioms JsProof.Test262.SmTypedOwn.endCheck
#print axioms JsProof.Test262.SmTypedOwn.message
#print axioms JsProof.Test262.SmTypedOwn.getProto
#print axioms JsProof.Test262.SmTypedOwn.names
#print axioms JsProof.Test262.SmTypedOwn.root
#print axioms JsProof.Test262.SmTypedOwn.search
#print axioms JsProof.Test262.SmTypedOwn.begin
#print axioms JsProof.Test262.SmTypedOwn.slot
#print axioms JsProof.Test262.SmTypedOwn.size
#print axioms JsProof.Test262.SmTypedOwn.parse
#print axioms JsProof.Test262.SmTypedOwn.Program.before
#print axioms JsProof.Test262.SmTypedOwn.Program.expected
#print axioms JsProof.Test262.SmTypedOwn.Program.check
#print axioms JsProof.Test262.SmTypedOwn.approved
#print axioms JsProof.Test262.SmTypedOwn.CheckedValues
#print axioms JsProof.Test262.SmTypedOwn.check_iff
#print axioms JsProof.Test262.SmTypedOwn.Body
#print axioms JsProof.Test262.SmTypedOwn.Runs
#print axioms JsProof.Test262.SmTypedOwn.approved_iff
#print axioms JsProof.Test262.SmTypedOwn.Pass
#print axioms JsProof.Test262.SmTypedOwn.verified
#print axioms JsProof.Test262.SmTypedOwn.Pass.replay
