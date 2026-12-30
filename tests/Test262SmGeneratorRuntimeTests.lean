import Test262SmGeneratorRuntime
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmGeneratorRuntime.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

open GeneratorMeta (ascii)
example : inspect "function f(){'use strict';} function* g() { yield 1; }" = none := by kernel_rfl

example : accepted (.create true [ascii "a",ascii "yield a"] true) = true := by kernel_rfl
example : accepted (.create false [ascii "a",ascii "return a"] false) = false := by kernel_rfl
example : accepted (.create false [ascii "with (x) return foo;"] true) = true := by kernel_rfl
example : accepted (.create false [ascii "'use strict';with(x)return foo;"] true) = false := by kernel_rfl
example : accepted (.raises (ascii "GeneratorFunction('yield', 'yield 81')")) = true := by kernel_rfl
example : accepted (.raises (ascii "GeneratorFunction('yield', 'yield 81'")) = false := by kernel_rfl
example : accepted (.raises (ascii "GeneratorFunction('a', 'return a')")) = false := by kernel_rfl
example : accepted (.raises (ascii "GeneratorFunction('\"use strict\"; with (x) return foo')")) = true :=
  by kernel_rfl
example : accepted (.showText [ascii "yield 50"] (ascii "function* anonymous(\n) {\nyield 50\n}")) = true :=
  by kernel_rfl
example : accepted (.showText [ascii "yield 50"] (ascii "function* anonymous() {yield 50}")) = false :=
  by kernel_rfl
example : expected [ascii "return",ascii "constructor",ascii "next",ascii "throw"] = true := by kernel_rfl
example : expected [ascii "throw",ascii "constructor",ascii "next",ascii "throw"] = false := by kernel_rfl
example : (matchChars (bytes literal) (bytes "function* g(){ yield 1; }")).isSome = false := by kernel_rfl



end JsProof.Test262.SmGeneratorRuntime.Tests

#print axioms JsProof.Test262.SmGeneratorRuntime.ownRoot
#print axioms JsProof.Test262.SmGeneratorRuntime.fnRoot
#print axioms JsProof.Test262.SmGeneratorRuntime.initial
#print axioms JsProof.Test262.SmGeneratorRuntime.calls
#print axioms JsProof.Test262.SmGeneratorRuntime.one
#print axioms JsProof.Test262.SmGeneratorRuntime.declared
#print axioms JsProof.Test262.SmGeneratorRuntime.Data
#print axioms JsProof.Test262.SmGeneratorRuntime.Roots
#print axioms JsProof.Test262.SmGeneratorRuntime.declared_roots
#print axioms JsProof.Test262.SmGeneratorRuntime.Instance
#print axioms JsProof.Test262.SmGeneratorRuntime.instance_of
#print axioms JsProof.Test262.SmGeneratorRuntime.Tests
#print axioms JsProof.Test262.SmGeneratorRuntime.tested
#print axioms JsProof.Test262.SmGeneratorRuntime.empty
#print axioms JsProof.Test262.SmGeneratorRuntime.array
#print axioms JsProof.Test262.SmGeneratorRuntime.iter
#print axioms JsProof.Test262.SmGeneratorRuntime.other
#print axioms JsProof.Test262.SmGeneratorRuntime.Relations
#print axioms JsProof.Test262.SmGeneratorRuntime.related
#print axioms JsProof.Test262.SmGeneratorRuntime.generator_prototypes
#print axioms JsProof.Test262.SmGeneratorRuntime.entries
#print axioms JsProof.Test262.SmGeneratorRuntime.start_at
#print axioms JsProof.Test262.SmGeneratorRuntime.earlier
#print axioms JsProof.Test262.SmGeneratorRuntime.names
#print axioms JsProof.Test262.SmGeneratorRuntime.symbols
#print axioms JsProof.Test262.SmGeneratorRuntime.sorted
#print axioms JsProof.Test262.SmGeneratorRuntime.Sorted
#print axioms JsProof.Test262.SmGeneratorRuntime.sorted_iff
#print axioms JsProof.Test262.SmGeneratorRuntime.f
#print axioms JsProof.Test262.SmGeneratorRuntime.g
#print axioms JsProof.Test262.SmGeneratorRuntime.common
#print axioms JsProof.Test262.SmGeneratorRuntime.fields
#print axioms JsProof.Test262.SmGeneratorRuntime.Compared
#print axioms JsProof.Test262.SmGeneratorRuntime.ComparedNames
#print axioms JsProof.Test262.SmGeneratorRuntime.compared
#print axioms JsProof.Test262.SmGeneratorRuntime.expected
#print axioms JsProof.Test262.SmGeneratorRuntime.expected_iff
#print axioms JsProof.Test262.SmGeneratorRuntime.Parameter
#print axioms JsProof.Test262.SmGeneratorRuntime.Body
#print axioms JsProof.Test262.SmGeneratorRuntime.formals
#print axioms JsProof.Test262.SmGeneratorRuntime.body
#print axioms JsProof.Test262.SmGeneratorRuntime.Parsed
#print axioms JsProof.Test262.SmGeneratorRuntime.block
#print axioms JsProof.Test262.SmGeneratorRuntime.parseArguments
#print axioms JsProof.Test262.SmGeneratorRuntime.Reparsed
#print axioms JsProof.Test262.SmGeneratorRuntime.separate
#print axioms JsProof.Test262.SmGeneratorRuntime.Parsed.invalid
#print axioms JsProof.Test262.SmGeneratorRuntime.invalid_iff
#print axioms JsProof.Test262.SmGeneratorRuntime.Parsed.shape
#print axioms JsProof.Test262.SmGeneratorRuntime.spelling
#print axioms JsProof.Test262.SmGeneratorRuntime.displayed
#print axioms JsProof.Test262.SmGeneratorRuntime.exact_display
#print axioms JsProof.Test262.SmGeneratorRuntime.hidden_display
#print axioms JsProof.Test262.SmGeneratorRuntime.Created
#print axioms JsProof.Test262.SmGeneratorRuntime.created
#print axioms JsProof.Test262.SmGeneratorRuntime.arguments
#print axioms JsProof.Test262.SmGeneratorRuntime.wrapper
#print axioms JsProof.Test262.SmGeneratorRuntime.CompiledWrapper
#print axioms JsProof.Test262.SmGeneratorRuntime.wrapped
#print axioms JsProof.Test262.SmGeneratorRuntime.Event
#print axioms JsProof.Test262.SmGeneratorRuntime.Event.arguments
#print axioms JsProof.Test262.SmGeneratorRuntime.Event.compare
#print axioms JsProof.Test262.SmGeneratorRuntime.accepted
#print axioms JsProof.Test262.SmGeneratorRuntime.Conforms
#print axioms JsProof.Test262.SmGeneratorRuntime.accepted_iff
#print axioms JsProof.Test262.SmGeneratorRuntime.h0
#print axioms JsProof.Test262.SmGeneratorRuntime.Step
#print axioms JsProof.Test262.SmGeneratorRuntime.step
#print axioms JsProof.Test262.SmGeneratorRuntime.Trace
#print axioms JsProof.Test262.SmGeneratorRuntime.errors
#print axioms JsProof.Test262.SmGeneratorRuntime.Trace.count
#print axioms JsProof.Test262.SmGeneratorRuntime.Trace.approved
#print axioms JsProof.Test262.SmGeneratorRuntime.trace_iff
#print axioms JsProof.Test262.SmGeneratorRuntime.literal
#print axioms JsProof.Test262.SmGeneratorRuntime.matchChars
#print axioms JsProof.Test262.SmGeneratorRuntime.matched
#print axioms JsProof.Test262.SmGeneratorRuntime.marker
#print axioms JsProof.Test262.SmGeneratorRuntime.piece
#print axioms JsProof.Test262.SmGeneratorRuntime.scheme
#print axioms JsProof.Test262.SmGeneratorRuntime.lex
#print axioms JsProof.Test262.SmGeneratorRuntime.fnStart
#print axioms JsProof.Test262.SmGeneratorRuntime.fnEnd
#print axioms JsProof.Test262.SmGeneratorRuntime.stmt
#print axioms JsProof.Test262.SmGeneratorRuntime.declare
#print axioms JsProof.Test262.SmGeneratorRuntime.compare
#print axioms JsProof.Test262.SmGeneratorRuntime.same
#print axioms JsProof.Test262.SmGeneratorRuntime.different
#print axioms JsProof.Test262.SmGeneratorRuntime.arrays
#print axioms JsProof.Test262.SmGeneratorRuntime.varName
#print axioms JsProof.Test262.SmGeneratorRuntime.member
#print axioms JsProof.Test262.SmGeneratorRuntime.objectCall
#print axioms JsProof.Test262.SmGeneratorRuntime.proto
#print axioms JsProof.Test262.SmGeneratorRuntime.props
#print axioms JsProof.Test262.SmGeneratorRuntime.cls
#print axioms JsProof.Test262.SmGeneratorRuntime.base
#print axioms JsProof.Test262.SmGeneratorRuntime.commonObject
#print axioms JsProof.Test262.SmGeneratorRuntime.fnPrototype
#print axioms JsProof.Test262.SmGeneratorRuntime.prelude
#print axioms JsProof.Test262.SmGeneratorRuntime.sortNamed
#print axioms JsProof.Test262.SmGeneratorRuntime.sameFlags
#print axioms JsProof.Test262.SmGeneratorRuntime.readInstance
#print axioms JsProof.Test262.SmGeneratorRuntime.anonymous
#print axioms JsProof.Test262.SmGeneratorRuntime.readPrototype
#print axioms JsProof.Test262.SmGeneratorRuntime.fourNames
#print axioms JsProof.Test262.SmGeneratorRuntime.readShared
#print axioms JsProof.Test262.SmGeneratorRuntime.instanceChecks
#print axioms JsProof.Test262.SmGeneratorRuntime.sameBegin
#print axioms JsProof.Test262.SmGeneratorRuntime.endCall
#print axioms JsProof.Test262.SmGeneratorRuntime.constructor
#print axioms JsProof.Test262.SmGeneratorRuntime.query
#print axioms JsProof.Test262.SmGeneratorRuntime.queries
#print axioms JsProof.Test262.SmGeneratorRuntime.perFunction
#print axioms JsProof.Test262.SmGeneratorRuntime.Program
#print axioms JsProof.Test262.SmGeneratorRuntime.parse
#print axioms JsProof.Test262.SmGeneratorRuntime.exercised
#print axioms JsProof.Test262.SmGeneratorRuntime.approved
#print axioms JsProof.Test262.SmGeneratorRuntime.Different
#print axioms JsProof.Test262.SmGeneratorRuntime.distinct
#print axioms JsProof.Test262.SmGeneratorRuntime.Runs
#print axioms JsProof.Test262.SmGeneratorRuntime.Runs.fresh_errors
#print axioms JsProof.Test262.SmGeneratorRuntime.approved_iff
#print axioms JsProof.Test262.SmGeneratorRuntime.Pass
#print axioms JsProof.Test262.SmGeneratorRuntime.verified
#print axioms JsProof.Test262.SmGeneratorRuntime.Pass.replay
