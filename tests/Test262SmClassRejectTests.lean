import Test262SmClassReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassReject.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : defaultEntry (some 5) (first "C") = none := by kernel_rfl
example : (frame false).receiver = some (.object CallTarget.global) := by kernel_rfl
example : (frame true).receiver = some .undef := by kernel_rfl
example : done.2.heap.nodes.length = arrayRealm.nodes.length + 3 := by kernel_rfl
example : inspect "class C {} assert.throws(TypeError,C);class D extends (class {}){}assert.throws(TypeError, D);" = some true := by kernel_rfl
example : inspect "function fail(){new.target();}assert.throws(TypeError,fail);" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,()=> new \"a\"(...Array())); assert.throws(TypeError,()=>new \"\"());assert.throws(TypeError,()=>new \"b\"(6));" = some true := by kernel_rfl
example : inspect "class C {} assert.throws(TypeError,C);class C extends (class {}){}assert.throws(TypeError, D);" = none := by kernel_rfl
example : inspect "class C {constructor(){}} assert.throws(TypeError,C);class D extends (class {}){}assert.throws(TypeError, D);" = none := by kernel_rfl
example : inspect "class C {} assert.throws(TypeError,C);class D extends (class {}){}assert.throws(TypeError, C);" = none := by kernel_rfl
example : inspect "function fail(){new.target;}assert.throws(TypeError,fail);" = none := by kernel_rfl
example : inspect "function fail(){new.target();}assert.throws(ReferenceError,fail);" = none := by kernel_rfl
example : inspect "function assert(){new.target();}assert.throws(TypeError,assert);" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()=> new \"a\"(...Array(1))); assert.throws(TypeError,()=>new \"\"());assert.throws(TypeError,()=>new \"b\"(6));" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()=> new \"a\"(. . .Array())); assert.throws(TypeError,()=>new \"\"());assert.throws(TypeError,()=>new \"b\"(6));" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()\n=> new \"a\"(...Array())); assert.throws(TypeError,()=>new \"\"());assert.throws(TypeError,()=>new \"b\"(6));" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,()=> new \"a\"(...Array())); assert.throws(TypeError,()=>new \"\"());assert.throws(TypeError,()=>new \"b\"(6));x();" = none := by kernel_rfl

end JsProof.Test262.SmClassReject.Tests

#print axioms JsProof.Test262.SmClassReject.lex
#print axioms JsProof.Test262.SmClassReject.scheme
#print axioms JsProof.Test262.SmClassReject.piece
#print axioms JsProof.Test262.SmClassReject.Program
#print axioms JsProof.Test262.SmClassReject.prefixOf
#print axioms JsProof.Test262.SmClassReject.given
#print axioms JsProof.Test262.SmClassReject.callback
#print axioms JsProof.Test262.SmClassReject.endOf
#print axioms JsProof.Test262.SmClassReject.parse
#print axioms JsProof.Test262.SmClassReject.Program.count
#print axioms JsProof.Test262.SmClassReject.defaultEntry
#print axioms JsProof.Test262.SmClassReject.onDefault
#print axioms JsProof.Test262.SmClassReject.callee
#print axioms JsProof.Test262.SmClassReject.Called
#print axioms JsProof.Test262.SmClassReject.called
#print axioms JsProof.Test262.SmClassReject.first
#print axioms JsProof.Test262.SmClassReject.anonymous
#print axioms JsProof.Test262.SmClassReject.second
#print axioms JsProof.Test262.SmClassReject.ClassesCalled
#print axioms JsProof.Test262.SmClassReject.classes
#print axioms JsProof.Test262.SmClassReject.root
#print axioms JsProof.Test262.SmClassReject.prepared
#print axioms JsProof.Test262.SmClassReject.frame
#print axioms JsProof.Test262.SmClassReject.invocation
#print axioms JsProof.Test262.SmClassReject.WithoutNew
#print axioms JsProof.Test262.SmClassReject.thunk
#print axioms JsProof.Test262.SmClassReject.contrast
#print axioms JsProof.Test262.SmClassReject.arrayObject
#print axioms JsProof.Test262.SmClassReject.arrayRealm
#print axioms JsProof.Test262.SmClassReject.empty
#print axioms JsProof.Test262.SmClassReject.withArray
#print axioms JsProof.Test262.SmClassReject.done
#print axioms JsProof.Test262.SmClassReject.emptyArray
#print axioms JsProof.Test262.SmClassReject.expansion
#print axioms JsProof.Test262.SmClassReject.EmptySpread
#print axioms JsProof.Test262.SmClassReject.empty_spread
#print axioms JsProof.Test262.SmClassReject.string
#print axioms JsProof.Test262.SmClassReject.one
#print axioms JsProof.Test262.SmClassReject.invalid
#print axioms JsProof.Test262.SmClassReject.Invalid
#print axioms JsProof.Test262.SmClassReject.strings
#print axioms JsProof.Test262.SmClassReject.Caught
#print axioms JsProof.Test262.SmClassReject.checked
#print axioms JsProof.Test262.SmClassReject.Caught.post
#print axioms JsProof.Test262.SmClassReject.Reasons
#print axioms JsProof.Test262.SmClassReject.Runs
#print axioms JsProof.Test262.SmClassReject.complete
#print axioms JsProof.Test262.SmClassReject.typeError
#print axioms JsProof.Test262.SmClassReject.constructors
#print axioms JsProof.Test262.SmClassReject.approved
#print axioms JsProof.Test262.SmClassReject.approved_iff
#print axioms JsProof.Test262.SmClassReject.Pass
#print axioms JsProof.Test262.SmClassReject.verified
#print axioms JsProof.Test262.SmClassReject.Pass.replay
