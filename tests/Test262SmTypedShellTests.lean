import Test262SmTypedShell
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedShell.Tests

open JsProof.Values JsProof.Objects


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : (roster .any).length = 20 := by kernel_rfl
example : TypedArrays.Entry.gate none .omitted = .error .typeError := by kernel_rfl
example : TypedArrays.Entry.gate (some 10) .omitted = .ok .empty := by kernel_rfl
example : (Ctor.mk .uint16 true).lookup = some ⟨.uint16,false⟩ := by kernel_rfl
example : (Ctor.mk .uint16 false).lookup = none := by kernel_rfl
example : inspect "for(var constructor of anyTypedArrayConstructors){ assert.throws(TypeError,()=> constructor());\nassert.throws(TypeError,()=> constructor(777));\nassert.throws(TypeError,()=> constructor.call(null));\nassert.throws(TypeError,()=> constructor.apply(null,[]));\nassert.throws(TypeError,()=> Reflect.apply(constructor,null,[])); }" = some true := by kernel_rfl
example : inspect "for(var constructor of anyTypedArrayConstructors){ var desc=Object.getOwnPropertyDescriptor(constructor.__proto__,'from');\nassert.sameValue(desc.configurable,true);\nassert.sameValue(desc.enumerable,false);\nassert.sameValue(desc.writable,true);\nassert.sameValue(constructor.from.length,1);\nassert.throws(TypeError,()=> new constructor.from()); }" = some true := by kernel_rfl
example : approved (.descriptor false false true 1) = false := by kernel_rfl
example : approved (.descriptor true true true 1) = false := by kernel_rfl
example : approved (.descriptor true false false 1) = false := by kernel_rfl
example : approved (.descriptor true false true 2) = false := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){}" = none := by kernel_rfl
example : inspect "for(var constructor of anyTypedArrayConstructors){assert.throws(TypeError,()\n=>constructor());}" = none := by kernel_rfl
example : inspect "for(var constructor of anyTypedArrayConstructors){var desc=Object.getOwnPropertyDescriptor(constructor,'from');}" = none := by kernel_rfl
example : inspect "for(var constructor of anyTypedArrayConstructors){var desc=Object.getOwnPropertyDescriptor(constructor.__proto__,'of');}" = none := by kernel_rfl


end JsProof.Test262.SmTypedShell.Tests

#print axioms JsProof.Test262.SmTypedShell.Ctor
#print axioms JsProof.Test262.SmTypedShell.order
#print axioms JsProof.Test262.SmTypedShell.Group
#print axioms JsProof.Test262.SmTypedShell.listFor
#print axioms JsProof.Test262.SmTypedShell.roster
#print axioms JsProof.Test262.SmTypedShell.Ctor.proto
#print axioms JsProof.Test262.SmTypedShell.Ctor.id
#print axioms JsProof.Test262.SmTypedShell.Ctor.value
#print axioms JsProof.Test262.SmTypedShell.Ctor.binding
#print axioms JsProof.Test262.SmTypedShell.Ctor.base
#print axioms JsProof.Test262.SmTypedShell.Ctor.lookup
#print axioms JsProof.Test262.SmTypedShell.membership
#print axioms JsProof.Test262.SmTypedShell.sizes
#print axioms JsProof.Test262.SmTypedShell.identities
#print axioms JsProof.Test262.SmTypedShell.predicate
#print axioms JsProof.Test262.SmTypedShell.no_bigint
#print axioms JsProof.Test262.SmTypedShell.frozen
#print axioms JsProof.Test262.SmTypedShell.readonly
#print axioms JsProof.Test262.SmTypedShell.source
#print axioms JsProof.Test262.SmTypedShell.arrayId
#print axioms JsProof.Test262.SmTypedShell.iteration
#print axioms JsProof.Test262.SmTypedShell.Read
#print axioms JsProof.Test262.SmTypedShell.exact_order
#print axioms JsProof.Test262.SmTypedShell.native
#print axioms JsProof.Test262.SmTypedShell.wrappers
#print axioms JsProof.Test262.SmTypedShell.combined
#print axioms JsProof.Test262.SmTypedShell.roster_read
#print axioms JsProof.Test262.SmTypedShell.Loop
#print axioms JsProof.Test262.SmTypedShell.loop_iff
#print axioms JsProof.Test262.SmTypedShell.Loop.each
#print axioms JsProof.Test262.SmTypedShell.Loop.count
#print axioms JsProof.Test262.SmTypedShell.fromDescriptor
#print axioms JsProof.Test262.SmTypedShell.classParent
#print axioms JsProof.Test262.SmTypedShell.ctorPrototype
#print axioms JsProof.Test262.SmTypedShell.functionObject
#print axioms JsProof.Test262.SmTypedShell.realm
#print axioms JsProof.Test262.SmTypedShell.legacy
#print axioms JsProof.Test262.SmTypedShell.Bound
#print axioms JsProof.Test262.SmTypedShell.bound
#print axioms JsProof.Test262.SmTypedShell.method
#print axioms JsProof.Test262.SmTypedShell.created
#print axioms JsProof.Test262.SmTypedShell.Surface
#print axioms JsProof.Test262.SmTypedShell.surface
#print axioms JsProof.Test262.SmTypedShell.actual
#print axioms JsProof.Test262.SmTypedShell.noNew
#print axioms JsProof.Test262.SmTypedShell.dispatch
#print axioms JsProof.Test262.SmTypedShell.callable
#print axioms JsProof.Test262.SmTypedShell.empty
#print axioms JsProof.Test262.SmTypedShell.nilValue
#print axioms JsProof.Test262.SmTypedShell.receiver
#print axioms JsProof.Test262.SmTypedShell.array
#print axioms JsProof.Test262.SmTypedShell.raw
#print axioms JsProof.Test262.SmTypedShell.stopped
#print axioms JsProof.Test262.SmTypedShell.Routes
#print axioms JsProof.Test262.SmTypedShell.routes
#print axioms JsProof.Test262.SmTypedShell.as_constructor
#print axioms JsProof.Test262.SmTypedShell.methodValue
#print axioms JsProof.Test262.SmTypedShell.constructorOps
#print axioms JsProof.Test262.SmTypedShell.NeverConstruct
#print axioms JsProof.Test262.SmTypedShell.refusal
#print axioms JsProof.Test262.SmTypedShell.Task
#print axioms JsProof.Test262.SmTypedShell.Visit
#print axioms JsProof.Test262.SmTypedShell.Complete
#print axioms JsProof.Test262.SmTypedShell.visit_all
#print axioms JsProof.Test262.SmTypedShell.complete_iff
#print axioms JsProof.Test262.SmTypedShell.count
#print axioms JsProof.Test262.SmTypedShell.lex
#print axioms JsProof.Test262.SmTypedShell.piece
#print axioms JsProof.Test262.SmTypedShell.scheme
#print axioms JsProof.Test262.SmTypedShell.Program
#print axioms JsProof.Test262.SmTypedShell.start
#print axioms JsProof.Test262.SmTypedShell.calls
#print axioms JsProof.Test262.SmTypedShell.sameValue
#print axioms JsProof.Test262.SmTypedShell.expect
#print axioms JsProof.Test262.SmTypedShell.descriptor
#print axioms JsProof.Test262.SmTypedShell.parse
#print axioms JsProof.Test262.SmTypedShell.agrees
#print axioms JsProof.Test262.SmTypedShell.approved
#print axioms JsProof.Test262.SmTypedShell.Described
#print axioms JsProof.Test262.SmTypedShell.unique
#print axioms JsProof.Test262.SmTypedShell.described_iff
#print axioms JsProof.Test262.SmTypedShell.Runs
#print axioms JsProof.Test262.SmTypedShell.approved_iff
#print axioms JsProof.Test262.SmTypedShell.Pass
#print axioms JsProof.Test262.SmTypedShell.verified
#print axioms JsProof.Test262.SmTypedShell.Pass.replay
