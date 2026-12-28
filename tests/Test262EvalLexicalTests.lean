import Test262EvalLexical
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalLexical.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def earlyProbe (arg : String) :=
  "assert.throws(ReferenceError,function(){(0,eval)(\"" ++ arg ++ "\");});"

theorem uninitialized : accepts (earlyProbe "typeof x; let x=5;") = true := by kernel_rfl

def scopes (query : String) :=
  "let outside=7;eval('let outside=3;');eval('\"use strict\";let outside;');" ++
  "eval('let xNonStrict;');assert.sameValue(typeof xNonStrict,'undefined');" ++
  "assert.throws(ReferenceError,function(){xNonStrict;});eval('\"use strict\";" ++ query ++ "');" ++
  "assert.sameValue(typeof xStrict,'undefined');assert.throws(ReferenceError,function(){xStrict;});"

theorem returnsToOuter : accepts (scopes "let xStrict=8;") = true := by kernel_rfl

theorem earlyClass : accepts (earlyProbe "typeof C; class C {}") = true := by kernel_rfl
theorem earlyConstant : accepts (earlyProbe "typeof x; const x=null;") = true := by kernel_rfl
theorem differentName : accepts (earlyProbe "typeof x; class C {}") = false := by kernel_rfl
theorem alreadyInitialized : accepts (earlyProbe "let x; typeof x;") = false := by kernel_rfl
theorem absent : accepts (earlyProbe "typeof x;") = false := by kernel_rfl
theorem malformed : accepts (earlyProbe "typeof x; const x;") = false := by kernel_rfl
theorem ignoredTail : accepts (earlyProbe "typeof x; let x; x;") = false := by kernel_rfl
theorem duplicate : accepts (earlyProbe "typeof x; let x; let x;") = false := by kernel_rfl
theorem wrongDeclaration : accepts (scopes "var xStrict=8;") = false := by kernel_rfl
theorem wrongFamily : accepts (scopes "class xStrict {}") = false := by kernel_rfl
theorem wrongName : accepts (scopes "let outside;") = false := by kernel_rfl
theorem extraOuter : accepts (scopes "let xStrict;" ++ "xStrict;") = false := by kernel_rfl

end JsProof.Test262.EvalLexical.Tests

#print axioms JsProof.Test262.EvalLexical.Kind
#print axioms JsProof.Test262.EvalLexical.Kind.fixed
#print axioms JsProof.Test262.EvalLexical.Declaration
#print axioms JsProof.Test262.EvalLexical.Binding
#print axioms JsProof.Test262.EvalLexical.select
#print axioms JsProof.Test262.EvalLexical.State
#print axioms JsProof.Test262.EvalLexical.enter
#print axioms JsProof.Test262.EvalLexical.leave
#print axioms JsProof.Test262.EvalLexical.shadows
#print axioms JsProof.Test262.EvalLexical.temporal
#print axioms JsProof.Test262.EvalLexical.fail
#print axioms JsProof.Test262.EvalLexical.observe
#print axioms JsProof.Test262.EvalLexical.typeOf_tdz
#print axioms JsProof.Test262.EvalLexical.typeOf_missing
#print axioms JsProof.Test262.EvalLexical.allocateClass
#print axioms JsProof.Test262.EvalLexical.classShape
#print axioms JsProof.Test262.EvalLexical.initializer
#print axioms JsProof.Test262.EvalLexical.initializer_cells
#print axioms JsProof.Test262.EvalLexical.boundValue
#print axioms JsProof.Test262.EvalLexical.initializedState
#print axioms JsProof.Test262.EvalLexical.establish
#print axioms JsProof.Test262.EvalLexical.establishes
#print axioms JsProof.Test262.EvalLexical.new_binding
#print axioms JsProof.Test262.EvalLexical.restore
#print axioms JsProof.Test262.EvalLexical.Body
#print axioms JsProof.Test262.EvalLexical.raw
#print axioms JsProof.Test262.EvalLexical.evaluate
#print axioms JsProof.Test262.EvalLexical.normal
#print axioms JsProof.Test262.EvalLexical.early
#print axioms JsProof.Test262.EvalLexical.older
#print axioms JsProof.Test262.EvalLexical.Read.name
#print axioms JsProof.Test262.EvalLexical.Read.decl
#print axioms JsProof.Test262.EvalLexical.Read.nested
#print axioms JsProof.Test262.EvalLexical.inner
#print axioms JsProof.Test262.EvalLexical.decode
#print axioms JsProof.Test262.EvalLexical.engine
#print axioms JsProof.Test262.EvalLexical.invoke
#print axioms JsProof.Test262.EvalLexical.Recovered
#print axioms JsProof.Test262.EvalLexical.invoke_iff
#print axioms JsProof.Test262.EvalLexical.invokes
#print axioms JsProof.Test262.EvalLexical.premature
#print axioms JsProof.Test262.EvalLexical.Family
#print axioms JsProof.Test262.EvalLexical.Kind.family
#print axioms JsProof.Test262.EvalLexical.Request
#print axioms JsProof.Test262.EvalLexical.Request.site
#print axioms JsProof.Test262.EvalLexical.checkedError
#print axioms JsProof.Test262.EvalLexical.checkedError_iff
#print axioms JsProof.Test262.EvalLexical.noInit
#print axioms JsProof.Test262.EvalLexical.Premature
#print axioms JsProof.Test262.EvalLexical.noInit_iff
#print axioms JsProof.Test262.EvalLexical.call
#print axioms JsProof.Test262.EvalLexical.Called
#print axioms JsProof.Test262.EvalLexical.call_iff
#print axioms JsProof.Test262.EvalLexical.Called.restore
#print axioms JsProof.Test262.EvalLexical.missing
#print axioms JsProof.Test262.EvalLexical.Missing
#print axioms JsProof.Test262.EvalLexical.missing_iff
#print axioms JsProof.Test262.EvalLexical.Sequence
#print axioms JsProof.Test262.EvalLexical.Sequence.kind
#print axioms JsProof.Test262.EvalLexical.Sequence.first
#print axioms JsProof.Test262.EvalLexical.run
#print axioms JsProof.Test262.EvalLexical.Observed
#print axioms JsProof.Test262.EvalLexical.run_iff
#print axioms JsProof.Test262.EvalLexical.Missing.store
#print axioms JsProof.Test262.EvalLexical.Observed.outer_binding
#print axioms JsProof.Test262.EvalLexical.Program
#print axioms JsProof.Test262.EvalLexical.lex
#print axioms JsProof.Test262.EvalLexical.Read.helper
#print axioms JsProof.Test262.EvalLexical.Read.request
#print axioms JsProof.Test262.EvalLexical.Read.query
#print axioms JsProof.Test262.EvalLexical.Read.check
#print axioms JsProof.Test262.EvalLexical.Read.multiple
#print axioms JsProof.Test262.EvalLexical.Read.script
#print axioms JsProof.Test262.EvalLexical.parse
#print axioms JsProof.Test262.EvalLexical.parse_iff
#print axioms JsProof.Test262.EvalLexical.check
#print axioms JsProof.Test262.EvalLexical.Effects
#print axioms JsProof.Test262.EvalLexical.caller_independent
#print axioms JsProof.Test262.EvalLexical.check_iff
#print axioms JsProof.Test262.EvalLexical.Pass
#print axioms JsProof.Test262.EvalLexical.pass_both
#print axioms JsProof.Test262.EvalLexical.replay
#print axioms JsProof.Test262.EvalLexical.Pass.effects
#print axioms JsProof.Test262.EvalLexical.Tests.uninitialized
#print axioms JsProof.Test262.EvalLexical.Tests.returnsToOuter
#print axioms JsProof.Test262.EvalLexical.Tests.earlyClass
#print axioms JsProof.Test262.EvalLexical.Tests.earlyConstant
#print axioms JsProof.Test262.EvalLexical.Tests.differentName
#print axioms JsProof.Test262.EvalLexical.Tests.alreadyInitialized
#print axioms JsProof.Test262.EvalLexical.Tests.absent
#print axioms JsProof.Test262.EvalLexical.Tests.malformed
#print axioms JsProof.Test262.EvalLexical.Tests.ignoredTail
#print axioms JsProof.Test262.EvalLexical.Tests.duplicate
#print axioms JsProof.Test262.EvalLexical.Tests.wrongDeclaration
#print axioms JsProof.Test262.EvalLexical.Tests.wrongFamily
#print axioms JsProof.Test262.EvalLexical.Tests.wrongName
#print axioms JsProof.Test262.EvalLexical.Tests.extraOuter
