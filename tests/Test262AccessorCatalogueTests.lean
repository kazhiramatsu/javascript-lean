import Test262AccessorCatalogue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AccessorCatalogue.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem globals :
    test "if(typeof (this.NaN)==='undefined')throw new Test262Error('bad'); if(typeof this[\"parseInt\"]!=='function')throw new Test262Error('missing');" = true := by kernel_rfl

theorem inherited_access :
    test "if(typeof Object.valueOf!=='function')throw new Test262Error('wrong'+(typeof Array.prototype));" = true := by kernel_rfl

theorem cached :
    test "if(typeof Function.prototype!=='function')throw new Test262Error('bad'); if(typeof Function.prototype['length']!=='number')throw new Test262Error('missing');" = true := by kernel_rfl

theorem wrong_callable :
    test "if(typeof Function.prototype!=='object')throw new Test262Error('bad');" = false := by kernel_rfl

theorem missing :
    test "if(typeof Date.prototype.getWhatever!=='undefined')throw new Test262Error('bad');" = false := by kernel_rfl

theorem incomplete :
    test "if(typeof Math.floor!=='function')throw new Test262Error('bad'); arbitrary();" = false := by kernel_rfl

theorem invalid_throw :
    test "if(typeof Array['length']!=='number')throw\nnew Test262Error('bad');" = false := by kernel_rfl

theorem double_shadow :
    test "var Object; if(typeof Object.valueOf!=='function')throw new Test262Error('bad');" = false := by kernel_rfl

theorem wrong_path :
    test "if(typeof Array.length.toString!=='function')throw new Test262Error('bad');" = false := by kernel_rfl

theorem unsupported_getter :
    data ⟨[⟨none,true,[(GeneratorMeta.key "" , .accessor (some 1) none true true)]⟩],()⟩
      0 (GeneratorMeta.key "") = none := by kernel_rfl

end JsProof.Test262.AccessorCatalogue.Tests

#print axioms JsProof.Test262.AccessorCatalogue.Slots
#print axioms JsProof.Test262.AccessorCatalogue.Family
#print axioms JsProof.Test262.AccessorCatalogue.Family.name
#print axioms JsProof.Test262.AccessorCatalogue.Family.proto
#print axioms JsProof.Test262.AccessorCatalogue.Family.global
#print axioms JsProof.Test262.AccessorCatalogue.Family.arity
#print axioms JsProof.Test262.AccessorCatalogue.classes
#print axioms JsProof.Test262.AccessorCatalogue.families
#print axioms JsProof.Test262.AccessorCatalogue.methodStart
#print axioms JsProof.Test262.AccessorCatalogue.tables
#print axioms JsProof.Test262.AccessorCatalogue.catalog
#print axioms JsProof.Test262.AccessorCatalogue.firstId
#print axioms JsProof.Test262.AccessorCatalogue.entries
#print axioms JsProof.Test262.AccessorCatalogue.methods
#print axioms JsProof.Test262.AccessorCatalogue.numeric
#print axioms JsProof.Test262.AccessorCatalogue.constant
#print axioms JsProof.Test262.AccessorCatalogue.numericFields
#print axioms JsProof.Test262.AccessorCatalogue.mathFields
#print axioms JsProof.Test262.AccessorCatalogue.prototype
#print axioms JsProof.Test262.AccessorCatalogue.constructor
#print axioms JsProof.Test262.AccessorCatalogue.math
#print axioms JsProof.Test262.AccessorCatalogue.parserBindings
#print axioms JsProof.Test262.AccessorCatalogue.global
#print axioms JsProof.Test262.AccessorCatalogue.realm
#print axioms JsProof.Test262.AccessorCatalogue.callable
#print axioms JsProof.Test262.AccessorCatalogue.roles
#print axioms JsProof.Test262.AccessorCatalogue.parsing_shared
#print axioms JsProof.Test262.AccessorCatalogue.data
#print axioms JsProof.Test262.AccessorCatalogue.Reads
#print axioms JsProof.Test262.AccessorCatalogue.data_iff
#print axioms JsProof.Test262.AccessorCatalogue.Reads.unchanged
#print axioms JsProof.Test262.AccessorCatalogue.resolve
#print axioms JsProof.Test262.AccessorCatalogue.Resolved
#print axioms JsProof.Test262.AccessorCatalogue.resolve_iff
#print axioms JsProof.Test262.AccessorCatalogue.unique
#print axioms JsProof.Test262.AccessorCatalogue.valueMethod
#print axioms JsProof.Test262.AccessorCatalogue.inherited
#print axioms JsProof.Test262.AccessorCatalogue.Question
#print axioms JsProof.Test262.AccessorCatalogue.Program
#print axioms JsProof.Test262.AccessorCatalogue.Question.failure
#print axioms JsProof.Test262.AccessorCatalogue.Question.Holds
#print axioms JsProof.Test262.AccessorCatalogue.Question.skipped
#print axioms JsProof.Test262.AccessorCatalogue.one
#print axioms JsProof.Test262.AccessorCatalogue.Satisfied
#print axioms JsProof.Test262.AccessorCatalogue.one_iff
#print axioms JsProof.Test262.AccessorCatalogue.valid
#print axioms JsProof.Test262.AccessorCatalogue.Passed
#print axioms JsProof.Test262.AccessorCatalogue.valid_iff
#print axioms JsProof.Test262.AccessorCatalogue.Passed.append
#print axioms JsProof.Test262.AccessorCatalogue.Passed.atSite
#print axioms JsProof.Test262.AccessorCatalogue.Passed.transport
#print axioms JsProof.Test262.AccessorCatalogue.check
#print axioms JsProof.Test262.AccessorCatalogue.Tokens
#print axioms JsProof.Test262.AccessorCatalogue.lex
#print axioms JsProof.Test262.AccessorCatalogue.Read.nameOK
#print axioms JsProof.Test262.AccessorCatalogue.Read.field
#print axioms JsProof.Test262.AccessorCatalogue.Read.path
#print axioms JsProof.Test262.AccessorCatalogue.Read.operand
#print axioms JsProof.Test262.AccessorCatalogue.Read.compare
#print axioms JsProof.Test262.AccessorCatalogue.Read.diagnostic
#print axioms JsProof.Test262.AccessorCatalogue.Read.statement
#print axioms JsProof.Test262.AccessorCatalogue.Read.block
#print axioms JsProof.Test262.AccessorCatalogue.parse
#print axioms JsProof.Test262.AccessorCatalogue.Read.consume
#print axioms JsProof.Test262.AccessorCatalogue.Read.Prefix
#print axioms JsProof.Test262.AccessorCatalogue.Read.consecutive
#print axioms JsProof.Test262.AccessorCatalogue.Read.Prefix.prepend
#print axioms JsProof.Test262.AccessorCatalogue.Read.complete
#print axioms JsProof.Test262.AccessorCatalogue.Read.exactLength
#print axioms JsProof.Test262.AccessorCatalogue.Part
#print axioms JsProof.Test262.AccessorCatalogue.Verified
#print axioms JsProof.Test262.AccessorCatalogue.Part.join
#print axioms JsProof.Test262.AccessorCatalogue.Part.last
#print axioms JsProof.Test262.AccessorCatalogue.whole
#print axioms JsProof.Test262.AccessorCatalogue.execute
#print axioms JsProof.Test262.AccessorCatalogue.last
#print axioms JsProof.Test262.AccessorCatalogue.execution
#print axioms JsProof.Test262.AccessorCatalogue.prior
#print axioms JsProof.Test262.AccessorCatalogue.Pass
#print axioms JsProof.Test262.AccessorCatalogue.pass_both
#print axioms JsProof.Test262.AccessorCatalogue.Pass.normal
#print axioms JsProof.Test262.AccessorCatalogue.replay
#print axioms JsProof.Test262.AccessorCatalogue.Tests.globals
#print axioms JsProof.Test262.AccessorCatalogue.Tests.inherited_access
#print axioms JsProof.Test262.AccessorCatalogue.Tests.cached
#print axioms JsProof.Test262.AccessorCatalogue.Tests.wrong_callable
#print axioms JsProof.Test262.AccessorCatalogue.Tests.missing
#print axioms JsProof.Test262.AccessorCatalogue.Tests.incomplete
#print axioms JsProof.Test262.AccessorCatalogue.Tests.invalid_throw
#print axioms JsProof.Test262.AccessorCatalogue.Tests.double_shadow
#print axioms JsProof.Test262.AccessorCatalogue.Tests.wrong_path
#print axioms JsProof.Test262.AccessorCatalogue.Tests.unsupported_getter
