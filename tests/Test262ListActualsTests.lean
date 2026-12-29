import Test262ListActuals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ListActuals.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def source (body args expected repeated : String) (sep := " ") :=
  "function __mFunc(){" ++ body ++ "};if (__mFunc(" ++ args ++ ") !== " ++ expected ++
  "){throw" ++ sep ++ "new Test262Error('changed' + (__mFunc(" ++ repeated ++ ")));}"

def count := "return arguments.length;"
def join := "var __accum=''; for (var i=0; i<arguments.length;++i){__accum+=arguments[i]};return __accum;"

theorem gaps : test (source count "[,,,]" "1" "[,,,]") = true := by kernel_rfl
theorem gapCount : test (source count "[,,,]" "3" "[,,,]") = false := by kernel_rfl
theorem mixture : test (source count "1,[],[,,,],'x'" "4" "1,[],[,,,],'x'") = true := by kernel_rfl
theorem suffix : test (source count "[,]" "1" "[,,]") = false := by kernel_rfl
theorem empty : test (source join "" "''" "") = true := by kernel_rfl
theorem order : test (source join "'b','a','cc'" "'bacc'" "'b','a','cc'") = true := by kernel_rfl
theorem swapped : test (source join "'b','a','cc'" "'abcc'" "'b','a','cc'") = false := by kernel_rfl
theorem unsupported : test (source join "3" "'3'" "3") = false := by kernel_rfl
theorem notNested : test (source count "[1]" "1" "[1]") = false := by kernel_rfl
theorem noThrowLine : test (source count "" "0" "" "/*\n*/") = false := by kernel_rfl
theorem noReturnLine : test (source "return\narguments.length;" "" "0" "") = false := by kernel_rfl
theorem noSuffix : test (source count "" "0" "" ++ ";x()") = false := by kernel_rfl
theorem argName : test (source "return arguments.size;" "1" "1" "1") = false := by kernel_rfl
theorem strictLength : test (source count "1" "'1'" "1") = false := by kernel_rfl
theorem wrongGuard : test (source "var __accum=''; for (var i=0;i<=arguments.length;++i){__accum+=arguments[i]};return __accum;" "" "''" "") = false := by kernel_rfl


end JsProof.Test262.ListActuals.Tests

#print axioms JsProof.Test262.ListActuals.proto
#print axioms JsProof.Test262.ListActuals.initial
#print axioms JsProof.Test262.ListActuals.Argument
#print axioms JsProof.Test262.ListActuals.gaps
#print axioms JsProof.Test262.ListActuals.one
#print axioms JsProof.Test262.ListActuals.Evaluated
#print axioms JsProof.Test262.ListActuals.one_iff
#print axioms JsProof.Test262.ListActuals.gap
#print axioms JsProof.Test262.ListActuals.sparse
#print axioms JsProof.Test262.ListActuals.actuals
#print axioms JsProof.Test262.ListActuals.Actuals
#print axioms JsProof.Test262.ListActuals.actuals_iff
#print axioms JsProof.Test262.ListActuals.Actuals.count
#print axioms JsProof.Test262.ListActuals.Frame
#print axioms JsProof.Test262.ListActuals.enter
#print axioms JsProof.Test262.ListActuals.Read
#print axioms JsProof.Test262.ListActuals.length_read
#print axioms JsProof.Test262.ListActuals.no_callee
#print axioms JsProof.Test262.ListActuals.index_read
#print axioms JsProof.Test262.ListActuals.Read.unique
#print axioms JsProof.Test262.ListActuals.gather
#print axioms JsProof.Test262.ListActuals.text
#print axioms JsProof.Test262.ListActuals.Iteration
#print axioms JsProof.Test262.ListActuals.Iteration.unique
#print axioms JsProof.Test262.ListActuals.traversal
#print axioms JsProof.Test262.ListActuals.loop
#print axioms JsProof.Test262.ListActuals.Expect
#print axioms JsProof.Test262.ListActuals.Program
#print axioms JsProof.Test262.ListActuals.returned
#print axioms JsProof.Test262.ListActuals.run
#print axioms JsProof.Test262.ListActuals.Checked
#print axioms JsProof.Test262.ListActuals.Runs
#print axioms JsProof.Test262.ListActuals.returned_iff
#print axioms JsProof.Test262.ListActuals.run_iff
#print axioms JsProof.Test262.ListActuals.Runs.length
#print axioms JsProof.Test262.ListActuals.Runs.ordered
#print axioms JsProof.Test262.ListActuals.Runs.array
#print axioms JsProof.Test262.ListActuals.Tokens
#print axioms JsProof.Test262.ListActuals.part
#print axioms JsProof.Test262.ListActuals.lex
#print axioms JsProof.Test262.ListActuals.scanned
#print axioms JsProof.Test262.ListActuals.Parser.elision
#print axioms JsProof.Test262.ListActuals.Parser.arg
#print axioms JsProof.Test262.ListActuals.Parser.list
#print axioms JsProof.Test262.ListActuals.Parser.call
#print axioms JsProof.Test262.ListActuals.Parser.body
#print axioms JsProof.Test262.ListActuals.Parser.expected
#print axioms JsProof.Test262.ListActuals.Parser.diagnostic
#print axioms JsProof.Test262.ListActuals.parse
#print axioms JsProof.Test262.ListActuals.succeeds
#print axioms JsProof.Test262.ListActuals.check
#print axioms JsProof.Test262.ListActuals.Effects
#print axioms JsProof.Test262.ListActuals.succeeds_iff
#print axioms JsProof.Test262.ListActuals.check_iff
#print axioms JsProof.Test262.ListActuals.Pass
#print axioms JsProof.Test262.ListActuals.pass_both
#print axioms JsProof.Test262.ListActuals.replay
#print axioms JsProof.Test262.ListActuals.Tests.gaps
#print axioms JsProof.Test262.ListActuals.Tests.gapCount
#print axioms JsProof.Test262.ListActuals.Tests.mixture
#print axioms JsProof.Test262.ListActuals.Tests.suffix
#print axioms JsProof.Test262.ListActuals.Tests.empty
#print axioms JsProof.Test262.ListActuals.Tests.order
#print axioms JsProof.Test262.ListActuals.Tests.swapped
#print axioms JsProof.Test262.ListActuals.Tests.unsupported
#print axioms JsProof.Test262.ListActuals.Tests.notNested
#print axioms JsProof.Test262.ListActuals.Tests.noThrowLine
#print axioms JsProof.Test262.ListActuals.Tests.noReturnLine
#print axioms JsProof.Test262.ListActuals.Tests.noSuffix
#print axioms JsProof.Test262.ListActuals.Tests.argName
#print axioms JsProof.Test262.ListActuals.Tests.strictLength
#print axioms JsProof.Test262.ListActuals.Tests.wrongGuard
