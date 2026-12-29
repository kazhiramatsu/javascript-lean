import Test262EqualityIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EqualityIdentity.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def symbols := "var symA=Symbol('same');var symB=Symbol('same');"
def pair := "var x,y;x={};y=x;"
def denial := "){throw new Test262Error('bad');}"

theorem strict_self : test (symbols ++ "assert.sameValue(symA.valueOf()===symA,true,'ok');") = true := by kernel_rfl
theorem loose_distinct : test (symbols ++ "assert.sameValue(symA.valueOf()==symB.valueOf(),false,'ok');") = true := by kernel_rfl
theorem negated_self : test (symbols ++ "assert.sameValue(symB!==symB.valueOf(),false,'ok');") = true := by kernel_rfl
theorem inverted : test ("if(!(new Object(-0)!==new Number(+0))" ++ denial) = true := by kernel_rfl
theorem aliasing : test (pair ++ "if((x!=y)!==false" ++ denial) = true := by kernel_rfl
theorem ordered : test ("if(new Boolean(false)===new Object(false)" ++ denial ++ pair ++ "if(!(x===y)" ++ denial) = true := by kernel_rfl
theorem no_coercion : test ("if((new String('1')==new Number(1))!==false" ++ denial) = true := by kernel_rfl
theorem mistaken_wrapper : test ("if(!(new Number(0)===new Number(0))" ++ denial) = false := by kernel_rfl
theorem mistaken_description : test (symbols ++ "assert.sameValue(symA==symB,true,'wrong');") = false := by kernel_rfl
theorem missing_copy : test ("if(x!==y" ++ denial) = false := by kernel_rfl
theorem extra_argument : test (symbols ++ "assert.sameValue(symA.valueOf(1)==symA,true,'wrong');") = false := by kernel_rfl
theorem symbol_registry : test ("var symA=Symbol.for('x');var symB=Symbol('x');assert.sameValue(symA===symB,false,'ok');") = false := by kernel_rfl
theorem mismatch_argument : test ("if(new Number(false)===new Object(false)" ++ denial) = false := by kernel_rfl
theorem hidden_call : test ("if(x===y){throw new Test262Error(g());}") = false := by kernel_rfl
theorem split_operator : test (pair ++ "if(x ! == y" ++ denial) = false := by kernel_rfl
theorem missing_check : test pair = false := by kernel_rfl
theorem missing_symbols : test symbols = false := by kernel_rfl
theorem dangling : test (pair ++ "if(x!==y" ++ denial ++ "x();") = false := by kernel_rfl


end JsProof.Test262.EqualityIdentity.Tests

#print axioms JsProof.Test262.EqualityIdentity.Operator
#print axioms JsProof.Test262.EqualityIdentity.Operator.answer
#print axioms JsProof.Test262.EqualityIdentity.Evaluates
#print axioms JsProof.Test262.EqualityIdentity.strict_object
#print axioms JsProof.Test262.EqualityIdentity.strict_symbol
#print axioms JsProof.Test262.EqualityIdentity.same_object
#print axioms JsProof.Test262.EqualityIdentity.same_symbol
#print axioms JsProof.Test262.EqualityIdentity.Evaluates.unique
#print axioms JsProof.Test262.EqualityIdentity.object_iff
#print axioms JsProof.Test262.EqualityIdentity.symbol_iff
#print axioms JsProof.Test262.EqualityIdentity.distinct
#print axioms JsProof.Test262.EqualityIdentity.alias
#print axioms JsProof.Test262.EqualityIdentity.SymbolsPair
#print axioms JsProof.Test262.EqualityIdentity.issue
#print axioms JsProof.Test262.EqualityIdentity.symbol_order
#print axioms JsProof.Test262.EqualityIdentity.repeated_description
#print axioms JsProof.Test262.EqualityIdentity.Local
#print axioms JsProof.Test262.EqualityIdentity.Local.id
#print axioms JsProof.Test262.EqualityIdentity.Reference
#print axioms JsProof.Test262.EqualityIdentity.reference
#print axioms JsProof.Test262.EqualityIdentity.Invoked
#print axioms JsProof.Test262.EqualityIdentity.valueOf_iff
#print axioms JsProof.Test262.EqualityIdentity.Obtained
#print axioms JsProof.Test262.EqualityIdentity.reference_iff
#print axioms JsProof.Test262.EqualityIdentity.Assertion
#print axioms JsProof.Test262.EqualityIdentity.equalSymbols
#print axioms JsProof.Test262.EqualityIdentity.SymbolCheck
#print axioms JsProof.Test262.EqualityIdentity.equalSymbols_iff
#print axioms JsProof.Test262.EqualityIdentity.AllSymbols
#print axioms JsProof.Test262.EqualityIdentity.symbols_iff
#print axioms JsProof.Test262.EqualityIdentity.independent
#print axioms JsProof.Test262.EqualityIdentity.arbitrary_history
#print axioms JsProof.Test262.EqualityIdentity.Scalar
#print axioms JsProof.Test262.EqualityIdentity.Scalar.value
#print axioms JsProof.Test262.EqualityIdentity.Scalar.valid
#print axioms JsProof.Test262.EqualityIdentity.Scalar.can_box
#print axioms JsProof.Test262.EqualityIdentity.Constructor
#print axioms JsProof.Test262.EqualityIdentity.Constructor.input
#print axioms JsProof.Test262.EqualityIdentity.Constructor.valid
#print axioms JsProof.Test262.EqualityIdentity.build
#print axioms JsProof.Test262.EqualityIdentity.Built
#print axioms JsProof.Test262.EqualityIdentity.build_iff
#print axioms JsProof.Test262.EqualityIdentity.wrapped
#print axioms JsProof.Test262.EqualityIdentity.fresh
#print axioms JsProof.Test262.EqualityIdentity.same_input
#print axioms JsProof.Test262.EqualityIdentity.fresh_pair
#print axioms JsProof.Test262.EqualityIdentity.signed_zero
#print axioms JsProof.Test262.EqualityIdentity.Store
#print axioms JsProof.Test262.EqualityIdentity.empty
#print axioms JsProof.Test262.EqualityIdentity.plain
#print axioms JsProof.Test262.EqualityIdentity.assign
#print axioms JsProof.Test262.EqualityIdentity.Operand
#print axioms JsProof.Test262.EqualityIdentity.eval
#print axioms JsProof.Test262.EqualityIdentity.Evaluated
#print axioms JsProof.Test262.EqualityIdentity.eval_iff
#print axioms JsProof.Test262.EqualityIdentity.Statement
#print axioms JsProof.Test262.EqualityIdentity.step
#print axioms JsProof.Test262.EqualityIdentity.Step
#print axioms JsProof.Test262.EqualityIdentity.step_iff
#print axioms JsProof.Test262.EqualityIdentity.alias_after_assign
#print axioms JsProof.Test262.EqualityIdentity.new_new
#print axioms JsProof.Test262.EqualityIdentity.drive
#print axioms JsProof.Test262.EqualityIdentity.Steps
#print axioms JsProof.Test262.EqualityIdentity.drive_iff
#print axioms JsProof.Test262.EqualityIdentity.Program
#print axioms JsProof.Test262.EqualityIdentity.ResultState
#print axioms JsProof.Test262.EqualityIdentity.run
#print axioms JsProof.Test262.EqualityIdentity.Runs
#print axioms JsProof.Test262.EqualityIdentity.run_iff
#print axioms JsProof.Test262.EqualityIdentity.deterministic
#print axioms JsProof.Test262.EqualityIdentity.Tokens
#print axioms JsProof.Test262.EqualityIdentity.lex
#print axioms JsProof.Test262.EqualityIdentity.Read.operator
#print axioms JsProof.Test262.EqualityIdentity.Read.diagnostic
#print axioms JsProof.Test262.EqualityIdentity.Read.scalar
#print axioms JsProof.Test262.EqualityIdentity.Read.brand
#print axioms JsProof.Test262.EqualityIdentity.Read.operand
#print axioms JsProof.Test262.EqualityIdentity.Read.Form
#print axioms JsProof.Test262.EqualityIdentity.Read.form
#print axioms JsProof.Test262.EqualityIdentity.Read.expected
#print axioms JsProof.Test262.EqualityIdentity.Read.statement
#print axioms JsProof.Test262.EqualityIdentity.Read.statements
#print axioms JsProof.Test262.EqualityIdentity.Read.declare
#print axioms JsProof.Test262.EqualityIdentity.Read.localId
#print axioms JsProof.Test262.EqualityIdentity.Read.reference
#print axioms JsProof.Test262.EqualityIdentity.Read.assertion
#print axioms JsProof.Test262.EqualityIdentity.Read.assertions
#print axioms JsProof.Test262.EqualityIdentity.parse
#print axioms JsProof.Test262.EqualityIdentity.succeeds
#print axioms JsProof.Test262.EqualityIdentity.check
#print axioms JsProof.Test262.EqualityIdentity.Effects
#print axioms JsProof.Test262.EqualityIdentity.succeeds_iff
#print axioms JsProof.Test262.EqualityIdentity.check_iff
#print axioms JsProof.Test262.EqualityIdentity.Pass
#print axioms JsProof.Test262.EqualityIdentity.pass_both
#print axioms JsProof.Test262.EqualityIdentity.replay
#print axioms JsProof.Test262.EqualityIdentity.Tests.strict_self
#print axioms JsProof.Test262.EqualityIdentity.Tests.loose_distinct
#print axioms JsProof.Test262.EqualityIdentity.Tests.negated_self
#print axioms JsProof.Test262.EqualityIdentity.Tests.inverted
#print axioms JsProof.Test262.EqualityIdentity.Tests.aliasing
#print axioms JsProof.Test262.EqualityIdentity.Tests.ordered
#print axioms JsProof.Test262.EqualityIdentity.Tests.no_coercion
#print axioms JsProof.Test262.EqualityIdentity.Tests.mistaken_wrapper
#print axioms JsProof.Test262.EqualityIdentity.Tests.mistaken_description
#print axioms JsProof.Test262.EqualityIdentity.Tests.missing_copy
#print axioms JsProof.Test262.EqualityIdentity.Tests.extra_argument
#print axioms JsProof.Test262.EqualityIdentity.Tests.symbol_registry
#print axioms JsProof.Test262.EqualityIdentity.Tests.mismatch_argument
#print axioms JsProof.Test262.EqualityIdentity.Tests.hidden_call
#print axioms JsProof.Test262.EqualityIdentity.Tests.split_operator
#print axioms JsProof.Test262.EqualityIdentity.Tests.missing_check
#print axioms JsProof.Test262.EqualityIdentity.Tests.missing_symbols
#print axioms JsProof.Test262.EqualityIdentity.Tests.dangling
