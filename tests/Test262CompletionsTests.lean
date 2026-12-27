import Test262CompletionsFlatRead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.Completions.Tests


def acceptable {α} (d : Driver α) (strict : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match parse ts with
    | some tests => check d strict tests
    | none => false
  | .error _ => false

def compare (body expected : String) :=
  "assert.sameValue(eval('" ++ body ++ "'), " ++ expected ++ ");"

theorem declaration_keeps : acceptable flat false
    (compare "15; let test262id71=35,test262id72;" "15") = true := by kernel_rfl

theorem declaration_discards_initializer : acceptable flat true
    (compare "var test262id29=46;" "46") = false := by kernel_rfl

theorem retained :
    acceptable flat true (compare "31;async function f() {}" "31") = true := by kernel_rfl

theorem no_previous :
    acceptable flat true (compare "class C{}" "undefined") = true := by kernel_rfl

theorem redeclaration :
    acceptable flat false (compare "let test262id2,test262id2;" "undefined") = false :=
  by kernel_rfl

theorem bare_const :
    acceptable flat true (compare "const test262id1;" "undefined") = false := by kernel_rfl

theorem invalid_line :
    acceptable flat false (compare "async/*\\n*/function f(){}" "undefined") = false :=
  by kernel_rfl

theorem extra_statement :
    acceptable flat false (compare "function f(){} 1;" "undefined") = false := by kernel_rfl

theorem no_harness_shadow :
    acceptable flat true (compare "var assert;" "undefined") = false := by kernel_rfl

theorem outer_suffix :
    acceptable flat true (compare "class C{}" "undefined" ++ "eval('');") = false :=
  by kernel_rfl

theorem vacuous : acceptable flat false "" = false := by kernel_rfl

theorem two_declarations :
    acceptable flat false (compare "function f(){}" "undefined" ++ compare "3;function f(){}" "3")
      = true := by kernel_rfl


end JsProof.Test262.Completions.Tests

#print axioms JsProof.Test262.Completions.Scalar
#print axioms JsProof.Test262.Completions.Scalar.datum
#print axioms JsProof.Test262.Completions.Scalar.test
#print axioms JsProof.Test262.Completions.Exit
#print axioms JsProof.Test262.Completions.Completion
#print axioms JsProof.Test262.Completions.empty
#print axioms JsProof.Test262.Completions.returned
#print axioms JsProof.Test262.Completions.undefined
#print axioms JsProof.Test262.Completions.Completion.fill
#print axioms JsProof.Test262.Completions.Completion.asValue
#print axioms JsProof.Test262.Completions.Completion.withUndefined
#print axioms JsProof.Test262.Completions.Completion.finishBreak
#print axioms JsProof.Test262.Completions.Completion.label
#print axioms JsProof.Test262.Completions.Completion.proceed
#print axioms JsProof.Test262.Completions.append
#print axioms JsProof.Test262.Completions.cleanup
#print axioms JsProof.Test262.Completions.Completion.fill_kind
#print axioms JsProof.Test262.Completions.Completion.replaced
#print axioms JsProof.Test262.Completions.Completion.kept
#print axioms JsProof.Test262.Completions.Completion.twice
#print axioms JsProof.Test262.Completions.Completion.hasValue
#print axioms JsProof.Test262.Completions.append_empty
#print axioms JsProof.Test262.Completions.empty_append
#print axioms JsProof.Test262.Completions.append_undefined
#print axioms JsProof.Test262.Completions.append_abrupt
#print axioms JsProof.Test262.Completions.append_assoc
#print axioms JsProof.Test262.Completions.cleanup_normal
#print axioms JsProof.Test262.Completions.cleanup_abrupt
#print axioms JsProof.Test262.Completions.empty_break
#print axioms JsProof.Test262.Completions.undefined_break
#print axioms JsProof.Test262.Completions.Flavor
#print axioms JsProof.Test262.Completions.Cell
#print axioms JsProof.Test262.Completions.Env
#print axioms JsProof.Test262.Completions.lookup
#print axioms JsProof.Test262.Completions.Event
#print axioms JsProof.Test262.Completions.World
#print axioms JsProof.Test262.Completions.State
#print axioms JsProof.Test262.Completions.Result
#print axioms JsProof.Test262.Completions.Action
#print axioms JsProof.Test262.Completions.isolated
#print axioms JsProof.Test262.Completions.World.enter
#print axioms JsProof.Test262.Completions.World.leave
#print axioms JsProof.Test262.Completions.isolated_iff
#print axioms JsProof.Test262.Completions.private_environment
#print axioms JsProof.Test262.Completions.caller_environment
#print axioms JsProof.Test262.Completions.State.emit
#print axioms JsProof.Test262.Completions.State.install
#print axioms JsProof.Test262.Completions.State.reserve
#print axioms JsProof.Test262.Completions.State.read
#print axioms JsProof.Test262.Completions.State.write
#print axioms JsProof.Test262.Completions.installed
#print axioms JsProof.Test262.Completions.other_name
#print axioms JsProof.Test262.Completions.write_read
#print axioms JsProof.Test262.Completions.State.declare
#print axioms JsProof.Test262.Completions.declared
#print axioms JsProof.Test262.Completions.lexAll
#print axioms JsProof.Test262.Completions.Tokens
#print axioms JsProof.Test262.Completions.Reader
#print axioms JsProof.Test262.Completions.less
#print axioms JsProof.Test262.Completions.subtract
#print axioms JsProof.Test262.Completions.readPart
#print axioms JsProof.Test262.Completions.scan
#print axioms JsProof.Test262.Completions.Scanned
#print axioms JsProof.Test262.Completions.scanned
#print axioms JsProof.Test262.Completions.Scanned.unique
#print axioms JsProof.Test262.Completions.nested
#print axioms JsProof.Test262.Completions.decoded
#print axioms JsProof.Test262.Completions.Sink
#print axioms JsProof.Test262.Completions.Message
#print axioms JsProof.Test262.Completions.Assertion
#print axioms JsProof.Test262.Completions.literal
#print axioms JsProof.Test262.Completions.same
#print axioms JsProof.Test262.Completions.message
#print axioms JsProof.Test262.Completions.direct
#print axioms JsProof.Test262.Completions.stored
#print axioms JsProof.Test262.Completions.directTail
#print axioms JsProof.Test262.Completions.parse
#print axioms JsProof.Test262.Completions.nonempty
#print axioms JsProof.Test262.Completions.Driver
#print axioms JsProof.Test262.Completions.World.publish
#print axioms JsProof.Test262.Completions.Message.success
#print axioms JsProof.Test262.Completions.Observation
#print axioms JsProof.Test262.Completions.Assertion.observe
#print axioms JsProof.Test262.Completions.one
#print axioms JsProof.Test262.Completions.Step
#print axioms JsProof.Test262.Completions.step_iff
#print axioms JsProof.Test262.Completions.Step.source
#print axioms JsProof.Test262.Completions.Step.strict_frame
#print axioms JsProof.Test262.Completions.Step.message
#print axioms JsProof.Test262.Completions.execute
#print axioms JsProof.Test262.Completions.Sequence
#print axioms JsProof.Test262.Completions.Sequence.replay
#print axioms JsProof.Test262.Completions.sequence_iff
#print axioms JsProof.Test262.Completions.Sequence.deterministic
#print axioms JsProof.Test262.Completions.Sequence.length
#print axioms JsProof.Test262.Completions.Sequence.values
#print axioms JsProof.Test262.Completions.Sequence.strict_frame
#print axioms JsProof.Test262.Completions.check
#print axioms JsProof.Test262.Completions.both
#print axioms JsProof.Test262.Completions.checked
#print axioms JsProof.Test262.Completions.Pass
#print axioms JsProof.Test262.Completions.pass
#print axioms JsProof.Test262.Completions.pass_both
#print axioms JsProof.Test262.Completions.Pass.replay
#print axioms JsProof.Test262.Completions.Pass.observed
#print axioms JsProof.Test262.Completions.Storage
#print axioms JsProof.Test262.Completions.Storage.lexical
#print axioms JsProof.Test262.Completions.Binding
#print axioms JsProof.Test262.Completions.Last
#print axioms JsProof.Test262.Completions.Flat
#print axioms JsProof.Test262.Completions.Last.lexical
#print axioms JsProof.Test262.Completions.reserveAll
#print axioms JsProof.Test262.Completions.bindValue
#print axioms JsProof.Test262.Completions.initializeAll
#print axioms JsProof.Test262.Completions.reserveDeclaration
#print axioms JsProof.Test262.Completions.evaluateDeclaration
#print axioms JsProof.Test262.Completions.Flat.eval
#print axioms JsProof.Test262.Completions.Flat.completion
#print axioms JsProof.Test262.Completions.Flat.result
#print axioms JsProof.Test262.Completions.hoisted
#print axioms JsProof.Test262.Completions.class_timing
#print axioms JsProof.Test262.Completions.bare_var
#print axioms JsProof.Test262.Completions.bare_let
#print axioms JsProof.Test262.Completions.prior
#print axioms JsProof.Test262.Completions.testName
#print axioms JsProof.Test262.Completions.readBinding
#print axioms JsProof.Test262.Completions.bindingRest
#print axioms JsProof.Test262.Completions.bindings
#print axioms JsProof.Test262.Completions.declaration
#print axioms JsProof.Test262.Completions.readFlat
#print axioms JsProof.Test262.Completions.flat
#print axioms JsProof.Test262.Completions.Step.declaration_result
#print axioms JsProof.Test262.Completions.Tests.declaration_keeps
#print axioms JsProof.Test262.Completions.Tests.declaration_discards_initializer
#print axioms JsProof.Test262.Completions.Tests.retained
#print axioms JsProof.Test262.Completions.Tests.no_previous
#print axioms JsProof.Test262.Completions.Tests.redeclaration
#print axioms JsProof.Test262.Completions.Tests.bare_const
#print axioms JsProof.Test262.Completions.Tests.invalid_line
#print axioms JsProof.Test262.Completions.Tests.extra_statement
#print axioms JsProof.Test262.Completions.Tests.no_harness_shadow
#print axioms JsProof.Test262.Completions.Tests.outer_suffix
#print axioms JsProof.Test262.Completions.Tests.vacuous
#print axioms JsProof.Test262.Completions.Tests.two_declarations
