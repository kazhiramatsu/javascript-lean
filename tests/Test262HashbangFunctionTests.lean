import Test262HashbangFunction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HashbangFunction.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : compile false ⟨[35,33],[]⟩ = some .blocked := by kernel_rfl
example : compile true ⟨[35,33],[35,33]⟩ = some (.syntax .params) := by kernel_rfl
example : compile true ⟨[],[35,33]⟩ = some (.syntax .body) := by kernel_rfl
example : compile true ⟨[],[34,35,33,34]⟩ = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = some true := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('#!', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('#!'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('#!', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('#!'),`${ctor.name} Construct body`);\n}" = some true := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('//\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = some false := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('x\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = some false := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.other} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async\nfunction(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()\n=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(TypeError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, GeneratorFunction, AsyncFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n}" = none := by kernel_rfl
example : inspect "const AsyncFunction=(async function(){}).constructor;\nconst GeneratorFunction=(function*(){}).constructor;\nconst AsyncGeneratorFunction=(async function*(){}).constructor;\nfor(const ctor of [ Function, AsyncFunction, GeneratorFunction, AsyncGeneratorFunction, ]){\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42', ''),`${ctor.name} Call argument`);\nassert.throws(SyntaxError,()=>ctor('\\x23!\\n42'),`${ctor.name} Call body`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42', ''),`${ctor.name} Construct argument`);\nassert.throws(SyntaxError,()=>new ctor('\\x23!\\n42'),`${ctor.name} Construct body`);\n};" = none := by kernel_rfl

end JsProof.Test262.HashbangFunction.Tests

#print axioms JsProof.Test262.HashbangFunction.Kind
#print axioms JsProof.Test262.HashbangFunction.Kind.name
#print axioms JsProof.Test262.HashbangFunction.kinds
#print axioms JsProof.Test262.HashbangFunction.Mode
#print axioms JsProof.Test262.HashbangFunction.Slot
#print axioms JsProof.Test262.HashbangFunction.Goal
#print axioms JsProof.Test262.HashbangFunction.Lead
#print axioms JsProof.Test262.HashbangFunction.forbidden
#print axioms JsProof.Test262.HashbangFunction.Slot.offset
#print axioms JsProof.Test262.HashbangFunction.Slot.args
#print axioms JsProof.Test262.HashbangFunction.Slot.source
#print axioms JsProof.Test262.HashbangFunction.Slot.parsed
#print axioms JsProof.Test262.HashbangFunction.literal
#print axioms JsProof.Test262.HashbangFunction.converted
#print axioms JsProof.Test262.HashbangFunction.Failure
#print axioms JsProof.Test262.HashbangFunction.compile
#print axioms JsProof.Test262.HashbangFunction.blocked
#print axioms JsProof.Test262.HashbangFunction.malformed
#print axioms JsProof.Test262.HashbangFunction.bad_iff
#print axioms JsProof.Test262.HashbangFunction.Failed
#print axioms JsProof.Test262.HashbangFunction.failed
#print axioms JsProof.Test262.HashbangFunction.Kind.id
#print axioms JsProof.Test262.HashbangFunction.Kind.base
#print axioms JsProof.Test262.HashbangFunction.Kind.lookup
#print axioms JsProof.Test262.HashbangFunction.Kind.field
#print axioms JsProof.Test262.HashbangFunction.constructor
#print axioms JsProof.Test262.HashbangFunction.base
#print axioms JsProof.Test262.HashbangFunction.expression
#print axioms JsProof.Test262.HashbangFunction.store
#print axioms JsProof.Test262.HashbangFunction.calls
#print axioms JsProof.Test262.HashbangFunction.Kind.Linked
#print axioms JsProof.Test262.HashbangFunction.linked
#print axioms JsProof.Test262.HashbangFunction.syntaxObject
#print axioms JsProof.Test262.HashbangFunction.errorConstructor
#print axioms JsProof.Test262.HashbangFunction.Mode.newTarget
#print axioms JsProof.Test262.HashbangFunction.Mode.request
#print axioms JsProof.Test262.HashbangFunction.target
#print axioms JsProof.Test262.HashbangFunction.label
#print axioms JsProof.Test262.HashbangFunction.Arguments
#print axioms JsProof.Test262.HashbangFunction.Arguments.input
#print axioms JsProof.Test262.HashbangFunction.approved
#print axioms JsProof.Test262.HashbangFunction.Checked
#print axioms JsProof.Test262.HashbangFunction.each
#print axioms JsProof.Test262.HashbangFunction.Attempt
#print axioms JsProof.Test262.HashbangFunction.attempt
#print axioms JsProof.Test262.HashbangFunction.round
#print axioms JsProof.Test262.HashbangFunction.trace
#print axioms JsProof.Test262.HashbangFunction.length
#print axioms JsProof.Test262.HashbangFunction.CheckedAll
#print axioms JsProof.Test262.HashbangFunction.block
#print axioms JsProof.Test262.HashbangFunction.checkedAll
#print axioms JsProof.Test262.HashbangFunction.Program
#print axioms JsProof.Test262.HashbangFunction.lex
#print axioms JsProof.Test262.HashbangFunction.bindConstructor
#print axioms JsProof.Test262.HashbangFunction.header
#print axioms JsProof.Test262.HashbangFunction.message
#print axioms JsProof.Test262.HashbangFunction.assertion
#print axioms JsProof.Test262.HashbangFunction.parse
#print axioms JsProof.Test262.HashbangFunction.Observed
#print axioms JsProof.Test262.HashbangFunction.evaluated
#print axioms JsProof.Test262.HashbangFunction.Pass
#print axioms JsProof.Test262.HashbangFunction.verified
#print axioms JsProof.Test262.HashbangFunction.Pass.replay
