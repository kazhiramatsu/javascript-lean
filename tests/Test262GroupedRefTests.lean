import Test262GroupedRef
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GroupedRef.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : onlySloppy (.bare 22 true) = true := by kernel_rfl
example : both (.bare 22 true) = false := by kernel_rfl
example : checked false (.bare 1 false) = none := by kernel_rfl
example (n : Nat) : approved false (.bare n true) = true := approved_iff.mpr ⟨_,(bare n).1⟩
example : inspect false "if (delete (x) !== true) { throw new Test262Error('test'); }" = some true := by kernel_rfl
example : inspect true "if (delete (x) !== true) { throw new Test262Error('test'); }" = some false := by kernel_rfl
example : inspect false "if (delete (x) !== false) { throw new Test262Error('test'); }" = some false := by kernel_rfl
example : inspect false "if (delete (((x))) !== true) { throw new Test262Error('test'); }" = some true := by kernel_rfl
example : inspect true "if (delete (((x))) !== true) { throw new Test262Error('test'); }" = some false := by kernel_rfl
example : inspect false "if (delete (((x))) !== false) { throw new Test262Error('test'); }" = some false := by kernel_rfl
example : inspect false "if (delete (((((((((((x))))))))))) !== true) { throw new Test262Error('test'); }" = some true := by kernel_rfl
example : inspect true "if (delete (((((((((((x))))))))))) !== true) { throw new Test262Error('test'); }" = some false := by kernel_rfl
example : inspect false "if (delete (((((((((((x))))))))))) !== false) { throw new Test262Error('test'); }" = some false := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = some true := by kernel_rfl
example : inspect true "if (typeof (x) !== \"undefined\") { throw new Test262Error('test' + (typeof (x))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof (object.prop) !== \"undefined\") { throw new Test262Error('test' + (typeof (object.prop))); }" = some true := by kernel_rfl
example : inspect true "if (typeof (((((x))))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((((x))))))); }\nvar object = {};\nif (delete (((((((object.prop))))))) !== true) { throw new Test262Error('test'); }\nif (typeof (((((((((object.prop))))))))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((((((((object.prop))))))))))); }" = some true := by kernel_rfl
example : inspect true "if (typeof (((x))) !== \"object\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = some false := by kernel_rfl
example : inspect true "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== false) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = some false := by kernel_rfl
example : inspect true "if (typeof (((x))) !== \"undefined!\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined!\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = some false := by kernel_rfl
example : inspect true "if (typeof (((x))) !== \"\\u0075ndefined!\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"\\u0075ndefined!\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = some false := by kernel_rfl
example : inspect false "if (delete x !== true) { throw new Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (delete ((((((((((((x)))))))))))) !== true) { throw new Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (void ((x)) !== true) { throw new Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (delete this.((x)) !== true) { throw new Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (delete ((x, 0)) !== true) { throw new Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (delete ((x.y)) !== true) { throw new Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (delete ((x)) !== true) { throw\nnew Test262Error('test'); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nlet object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object['prop']) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar x = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar obj = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\" + \"x\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x )) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }void 0;" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) === \"undefined\") { throw new Test262Error('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "if (typeof (((x))) !== \"undefined\") { throw new TypeError('test' + (typeof (((x))))); }\nvar object = {};\nif (delete (object.prop) !== true) { throw new Test262Error('test'); }\nif (typeof ((object.prop)) !== \"undefined\") { throw new Test262Error('test' + (typeof ((object.prop)))); }" = none := by kernel_rfl
example : inspect false "" = none := by kernel_rfl

end JsProof.Test262.GroupedRef.Tests

#print axioms JsProof.Test262.GroupedRef.Ref
#print axioms JsProof.Test262.GroupedRef.Expression
#print axioms JsProof.Test262.GroupedRef.Expression.operand
#print axioms JsProof.Test262.GroupedRef.nest
#print axioms JsProof.Test262.GroupedRef.preserves
#print axioms JsProof.Test262.GroupedRef.Ref.raw
#print axioms JsProof.Test262.GroupedRef.dropRef
#print axioms JsProof.Test262.GroupedRef.deletes
#print axioms JsProof.Test262.GroupedRef.unresolved
#print axioms JsProof.Test262.GroupedRef.readType
#print axioms JsProof.Test262.GroupedRef.reads
#print axioms JsProof.Test262.GroupedRef.absent
#print axioms JsProof.Test262.GroupedRef.sloppy
#print axioms JsProof.Test262.GroupedRef.early_error
#print axioms JsProof.Test262.GroupedRef.locked
#print axioms JsProof.Test262.GroupedRef.Program
#print axioms JsProof.Test262.GroupedRef.parens
#print axioms JsProof.Test262.GroupedRef.declaration
#print axioms JsProof.Test262.GroupedRef.prepared
#print axioms JsProof.Test262.GroupedRef.install
#print axioms JsProof.Test262.GroupedRef.checked
#print axioms JsProof.Test262.GroupedRef.Passed
#print axioms JsProof.Test262.GroupedRef.checked_iff
#print axioms JsProof.Test262.GroupedRef.approved
#print axioms JsProof.Test262.GroupedRef.approved_iff
#print axioms JsProof.Test262.GroupedRef.unique
#print axioms JsProof.Test262.GroupedRef.bare
#print axioms JsProof.Test262.GroupedRef.before
#print axioms JsProof.Test262.GroupedRef.after
#print axioms JsProof.Test262.GroupedRef.state
#print axioms JsProof.Test262.GroupedRef.member
#print axioms JsProof.Test262.GroupedRef.all_depths
#print axioms JsProof.Test262.GroupedRef.lex
#print axioms JsProof.Test262.GroupedRef.Read.base
#print axioms JsProof.Test262.GroupedRef.Read.inner
#print axioms JsProof.Test262.GroupedRef.Read.group
#print axioms JsProof.Test262.GroupedRef.Read.failure
#print axioms JsProof.Test262.GroupedRef.Read.kind
#print axioms JsProof.Test262.GroupedRef.Read.remove
#print axioms JsProof.Test262.GroupedRef.parse
#print axioms JsProof.Test262.GroupedRef.both
#print axioms JsProof.Test262.GroupedRef.onlySloppy
#print axioms JsProof.Test262.GroupedRef.Pass
#print axioms JsProof.Test262.GroupedRef.proof
#print axioms JsProof.Test262.GroupedRef.verified
#print axioms JsProof.Test262.GroupedRef.verifiedSloppy
#print axioms JsProof.Test262.GroupedRef.Pass.replay
