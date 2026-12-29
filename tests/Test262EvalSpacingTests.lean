import Test262EvalSpacing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EvalSpacing.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def result (mode : Bool) (s : String) : Option ClassicForDeep.Cell := do
  let .ok ts := lex s | none
  let p ← parse ts
  run mode p

def bracketed := "if(eval('Number[\\u2003\\u2029\"POSITIVE_INFINITY\"\\uFEFF]') !== Number.POSITIVE_INFINITY){throw new Test262Error('mismatch');}"
def variableTest := "assert.sameValue(eval('var x = 0; typeof\\u0009\\u2028x'),'number','a');"
def groupedTest := "assert.sameValue(eval('typeof(0)'),'number','b');"

theorem mixed : test (variableTest ++ bracketed ++ groupedTest ++ variableTest) = true := by kernel_rfl
theorem strict_local : result true (variableTest ++ variableTest) = some .missing := by kernel_rfl
theorem repeated :
    result false (variableTest ++ groupedTest ++ variableTest) = some (.own true (.num 0)) := by kernel_rfl
theorem pristine : result false bracketed = some .missing := by kernel_rfl
theorem boundary : decode (binding [0x180e]) = none := by kernel_rfl
theorem nel : decode (bracket [0x0085] []) = none := by kernel_rfl
theorem malformed : decode (bracket [] [0xd800]) = none := by kernel_rfl
theorem empty : test "" = false := by kernel_rfl
theorem wrong_name : test "assert.sameValue(eval('var x = 0; typeof y'),'number','bad');" = false := by kernel_rfl
theorem no_join : test "assert.sameValue(eval('var x = 0; typeofx'),'number','bad');" = false := by kernel_rfl
theorem invented : test "assert.sameValue(eval('typeof(0)'),'object','bad');" = false := by kernel_rfl
theorem strict_pair : test "if(eval('typeof(0)') !== Number.POSITIVE_INFINITY){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem indirect : test "assert.sameValue((0,eval)('typeof(0)'),'number','bad');" = false := by kernel_rfl
theorem redeclare : test ("var x;" ++ variableTest) = false := by kernel_rfl
theorem tail : test (bracketed ++ "x++;") = false := by kernel_rfl
theorem inner_tail : test "assert.sameValue(eval('typeof(0);x++'),'number','bad');" = false := by kernel_rfl
theorem split_throw : test "if(eval('Number[\"POSITIVE_INFINITY\"]') !== Number.POSITIVE_INFINITY){throw\nnew Test262Error('bad');}" = false := by kernel_rfl
theorem key : test "if(eval('Number[\"NEGATIVE_INFINITY\"]') !== Number.POSITIVE_INFINITY){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem receiver : test "if(eval('Number[\"POSITIVE_INFINITY\"]') !== x.POSITIVE_INFINITY){throw new Test262Error('bad');}" = false := by kernel_rfl


end JsProof.Test262.EvalSpacing.Tests

#print axioms JsProof.Test262.EvalSpacing.Term
#print axioms JsProof.Test262.EvalSpacing.strip
#print axioms JsProof.Test262.EvalSpacing.strips
#print axioms JsProof.Test262.EvalSpacing.stripped
#print axioms JsProof.Test262.EvalSpacing.beginNumber
#print axioms JsProof.Test262.EvalSpacing.infinityKey
#print axioms JsProof.Test262.EvalSpacing.startVar
#print axioms JsProof.Test262.EvalSpacing.bracket
#print axioms JsProof.Test262.EvalSpacing.binding
#print axioms JsProof.Test262.EvalSpacing.readBracket
#print axioms JsProof.Test262.EvalSpacing.readBinding
#print axioms JsProof.Test262.EvalSpacing.decode
#print axioms JsProof.Test262.EvalSpacing.bracket_gaps
#print axioms JsProof.Test262.EvalSpacing.binding_gap
#print axioms JsProof.Test262.EvalSpacing.grouped
#print axioms JsProof.Test262.EvalSpacing.joined
#print axioms JsProof.Test262.EvalSpacing.leading
#print axioms JsProof.Test262.EvalSpacing.bracket_exact
#print axioms JsProof.Test262.EvalSpacing.binding_exact
#print axioms JsProof.Test262.EvalSpacing.Spelling
#print axioms JsProof.Test262.EvalSpacing.decode_iff
#print axioms JsProof.Test262.EvalSpacing.infinity
#print axioms JsProof.Test262.EvalSpacing.property
#print axioms JsProof.Test262.EvalSpacing.getInfinity
#print axioms JsProof.Test262.EvalSpacing.number_slot
#print axioms JsProof.Test262.EvalSpacing.descriptor
#print axioms JsProof.Test262.EvalSpacing.field_reads
#print axioms JsProof.Test262.EvalSpacing.previous
#print axioms JsProof.Test262.EvalSpacing.assigned
#print axioms JsProof.Test262.EvalSpacing.lookup
#print axioms JsProof.Test262.EvalSpacing.written
#print axioms JsProof.Test262.EvalSpacing.fresh
#print axioms JsProof.Test262.EvalSpacing.private_scope
#print axioms JsProof.Test262.EvalSpacing.reuse
#print axioms JsProof.Test262.EvalSpacing.idempotent
#print axioms JsProof.Test262.EvalSpacing.parseText
#print axioms JsProof.Test262.EvalSpacing.interpret
#print axioms JsProof.Test262.EvalSpacing.engine
#print axioms JsProof.Test262.EvalSpacing.Term.value
#print axioms JsProof.Test262.EvalSpacing.Term.after
#print axioms JsProof.Test262.EvalSpacing.interpreted
#print axioms JsProof.Test262.EvalSpacing.invoke
#print axioms JsProof.Test262.EvalSpacing.blocked
#print axioms JsProof.Test262.EvalSpacing.direct
#print axioms JsProof.Test262.EvalSpacing.invoke_iff
#print axioms JsProof.Test262.EvalSpacing.property_gaps
#print axioms JsProof.Test262.EvalSpacing.type_gap
#print axioms JsProof.Test262.EvalSpacing.Site
#print axioms JsProof.Test262.EvalSpacing.Site.rhs
#print axioms JsProof.Test262.EvalSpacing.Site.declares
#print axioms JsProof.Test262.EvalSpacing.step
#print axioms JsProof.Test262.EvalSpacing.Passed
#print axioms JsProof.Test262.EvalSpacing.step_iff
#print axioms JsProof.Test262.EvalSpacing.Passed.post
#print axioms JsProof.Test262.EvalSpacing.Passed.property
#print axioms JsProof.Test262.EvalSpacing.Series
#print axioms JsProof.Test262.EvalSpacing.steps
#print axioms JsProof.Test262.EvalSpacing.steps_iff
#print axioms JsProof.Test262.EvalSpacing.Series.effects
#print axioms JsProof.Test262.EvalSpacing.Series.split
#print axioms JsProof.Test262.EvalSpacing.Program
#print axioms JsProof.Test262.EvalSpacing.run
#print axioms JsProof.Test262.EvalSpacing.Runs
#print axioms JsProof.Test262.EvalSpacing.run_iff
#print axioms JsProof.Test262.EvalSpacing.Runs.strict
#print axioms JsProof.Test262.EvalSpacing.Runs.loose
#print axioms JsProof.Test262.EvalSpacing.Tokens
#print axioms JsProof.Test262.EvalSpacing.lex
#print axioms JsProof.Test262.EvalSpacing.Read.argument
#print axioms JsProof.Test262.EvalSpacing.Read.conditional
#print axioms JsProof.Test262.EvalSpacing.Read.assertion
#print axioms JsProof.Test262.EvalSpacing.Read.site
#print axioms JsProof.Test262.EvalSpacing.Read.all
#print axioms JsProof.Test262.EvalSpacing.Read.Sites
#print axioms JsProof.Test262.EvalSpacing.Read.sites_iff
#print axioms JsProof.Test262.EvalSpacing.parse
#print axioms JsProof.Test262.EvalSpacing.parse_iff
#print axioms JsProof.Test262.EvalSpacing.succeeds
#print axioms JsProof.Test262.EvalSpacing.check
#print axioms JsProof.Test262.EvalSpacing.Effects
#print axioms JsProof.Test262.EvalSpacing.succeeds_iff
#print axioms JsProof.Test262.EvalSpacing.check_iff
#print axioms JsProof.Test262.EvalSpacing.Pass
#print axioms JsProof.Test262.EvalSpacing.pass_both
#print axioms JsProof.Test262.EvalSpacing.replay
#print axioms JsProof.Test262.EvalSpacing.returned
#print axioms JsProof.Test262.EvalSpacing.Tests.mixed
#print axioms JsProof.Test262.EvalSpacing.Tests.strict_local
#print axioms JsProof.Test262.EvalSpacing.Tests.repeated
#print axioms JsProof.Test262.EvalSpacing.Tests.pristine
#print axioms JsProof.Test262.EvalSpacing.Tests.boundary
#print axioms JsProof.Test262.EvalSpacing.Tests.nel
#print axioms JsProof.Test262.EvalSpacing.Tests.malformed
#print axioms JsProof.Test262.EvalSpacing.Tests.empty
#print axioms JsProof.Test262.EvalSpacing.Tests.wrong_name
#print axioms JsProof.Test262.EvalSpacing.Tests.no_join
#print axioms JsProof.Test262.EvalSpacing.Tests.invented
#print axioms JsProof.Test262.EvalSpacing.Tests.strict_pair
#print axioms JsProof.Test262.EvalSpacing.Tests.indirect
#print axioms JsProof.Test262.EvalSpacing.Tests.redeclare
#print axioms JsProof.Test262.EvalSpacing.Tests.tail
#print axioms JsProof.Test262.EvalSpacing.Tests.inner_tail
#print axioms JsProof.Test262.EvalSpacing.Tests.split_throw
#print axioms JsProof.Test262.EvalSpacing.Tests.key
#print axioms JsProof.Test262.EvalSpacing.Tests.receiver
