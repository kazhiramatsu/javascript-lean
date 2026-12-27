import Test262Reflexivity
import Test262DynamicDormant

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.DynamicDormant.Tests

private def code := "var smoosh; function smoosh() {} let f = () => import(import('',), {},);"

theorem both_modes : ∀ strict, Pass strict code := both (by kernel_rfl)

theorem inactive : ((decode true code).map (fun p => (p.body.depth,p.value true))) =
    some (2,some .directive) := by kernel_rfl

theorem called : check (code ++ " f();") = false := by kernel_rfl


theorem function_value : (decode false "(async () => await import(''));").map
    (fun p => p.value false) = some (some (.function 0)) := by kernel_rfl

theorem missing_paren : check "(async () => await import('');" = false := by kernel_rfl
theorem double_paren : check "(async () => await import('')));" = false := by kernel_rfl

theorem no_split_return :
    check "function fn() { return\nimport('unused') }" = false := by kernel_rfl

theorem no_split_arrow :
    check "let f = ()\n=> import('unused');" = false := by kernel_rfl

theorem no_spread :
    check "let f = () => import(...args);" = false := by kernel_rfl

theorem no_empty_args :
    check "async function f() { await import(); }" = false := by kernel_rfl

theorem no_new :
    check "async function f() { new import('').prop; }" = false := by kernel_rfl

theorem no_proposal :
    check "async function f() { import.source('x'); }" = false := by kernel_rfl

end JsProof.Test262.DynamicDormant.Tests

#print axioms JsProof.Test262.DynamicSyntax.Tokens
#print axioms JsProof.Test262.DynamicSyntax.Reader
#print axioms JsProof.Test262.DynamicSyntax.Tail
#print axioms JsProof.Test262.DynamicSyntax.Expr
#print axioms JsProof.Test262.DynamicSyntax.Expr.depth
#print axioms JsProof.Test262.DynamicSyntax.Expr.base
#print axioms JsProof.Test262.DynamicSyntax.Expr.tails
#print axioms JsProof.Test262.DynamicSyntax.Expr.positive
#print axioms JsProof.Test262.DynamicSyntax.Expr.count
#print axioms JsProof.Test262.DynamicSyntax.Tail.site
#print axioms JsProof.Test262.DynamicSyntax.Tail.permitted
#print axioms JsProof.Test262.DynamicSyntax.Tail.check
#print axioms JsProof.Test262.DynamicSyntax.Expr.permitted
#print axioms JsProof.Test262.DynamicSyntax.tokens
#print axioms JsProof.Test262.DynamicSyntax.tokenized
#print axioms JsProof.Test262.DynamicSyntax.same_tokens
#print axioms JsProof.Test262.DynamicSyntax.Read.suffix
#print axioms JsProof.Test262.DynamicSyntax.Read.expr
#print axioms JsProof.Test262.DynamicSyntax.Read.request
#print axioms JsProof.Test262.DynamicSyntax.Read.prelude
#print axioms JsProof.Test262.DynamicSyntax.Read.arrow
#print axioms JsProof.Test262.DynamicSyntax.Read.onLine
#print axioms JsProof.Test262.DynamicSyntax.Read.semi
#print axioms JsProof.Test262.DynamicSyntax.Read.endFile
#print axioms JsProof.Test262.DynamicDormant.Form
#print axioms JsProof.Test262.DynamicDormant.Program
#print axioms JsProof.Test262.DynamicDormant.TailReader
#print axioms JsProof.Test262.DynamicDormant.block
#print axioms JsProof.Test262.DynamicDormant.localArrow
#print axioms JsProof.Test262.DynamicDormant.asyncArrow
#print axioms JsProof.Test262.DynamicDormant.ordinary
#print axioms JsProof.Test262.DynamicDormant.asynchronous
#print axioms JsProof.Test262.DynamicDormant.closure
#print axioms JsProof.Test262.DynamicDormant.parse
#print axioms JsProof.Test262.DynamicDormant.decode
#print axioms JsProof.Test262.DynamicDormant.Reads
#print axioms JsProof.Test262.DynamicDormant.decoded
#print axioms JsProof.Test262.DynamicDormant.Reads.scanned
#print axioms JsProof.Test262.DynamicDormant.Name
#print axioms JsProof.Test262.DynamicDormant.Place
#print axioms JsProof.Test262.DynamicDormant.Form.place
#print axioms JsProof.Test262.DynamicDormant.Closure
#print axioms JsProof.Test262.DynamicDormant.Result
#print axioms JsProof.Test262.DynamicDormant.Env
#print axioms JsProof.Test262.DynamicDormant.initial
#print axioms JsProof.Test262.DynamicDormant.Env.create
#print axioms JsProof.Test262.DynamicDormant.Command
#print axioms JsProof.Test262.DynamicDormant.Host
#print axioms JsProof.Test262.DynamicDormant.step
#print axioms JsProof.Test262.DynamicDormant.execute
#print axioms JsProof.Test262.DynamicDormant.prelude
#print axioms JsProof.Test262.DynamicDormant.Program.closure
#print axioms JsProof.Test262.DynamicDormant.Program.code
#print axioms JsProof.Test262.DynamicDormant.Program.eval
#print axioms JsProof.Test262.DynamicDormant.environment
#print axioms JsProof.Test262.DynamicDormant.instantiated
#print axioms JsProof.Test262.DynamicDormant.direct
#print axioms JsProof.Test262.DynamicDormant.Program.final
#print axioms JsProof.Test262.DynamicDormant.Program.id
#print axioms JsProof.Test262.DynamicDormant.Program.value
#print axioms JsProof.Test262.DynamicDormant.Program.stored
#print axioms JsProof.Test262.DynamicDormant.Program.no_call
#print axioms JsProof.Test262.DynamicDormant.Program.duplicate_preserved
#print axioms JsProof.Test262.DynamicDormant.Normal
#print axioms JsProof.Test262.DynamicDormant.Program.normal
#print axioms JsProof.Test262.DynamicDormant.check
#print axioms JsProof.Test262.DynamicDormant.Pass
#print axioms JsProof.Test262.DynamicDormant.same
#print axioms JsProof.Test262.DynamicDormant.both
#print axioms JsProof.Test262.DynamicDormant.pass_iff
#print axioms JsProof.Test262.DynamicDormant.Pass.evidence
#print axioms JsProof.Test262.DynamicDormant.Tests.both_modes
#print axioms JsProof.Test262.DynamicDormant.Tests.inactive
#print axioms JsProof.Test262.DynamicDormant.Tests.called
#print axioms JsProof.Test262.DynamicDormant.Tests.function_value
#print axioms JsProof.Test262.DynamicDormant.Tests.missing_paren
#print axioms JsProof.Test262.DynamicDormant.Tests.double_paren
#print axioms JsProof.Test262.DynamicDormant.Tests.no_split_return
#print axioms JsProof.Test262.DynamicDormant.Tests.no_split_arrow
#print axioms JsProof.Test262.DynamicDormant.Tests.no_spread
#print axioms JsProof.Test262.DynamicDormant.Tests.no_empty_args
#print axioms JsProof.Test262.DynamicDormant.Tests.no_new
#print axioms JsProof.Test262.DynamicDormant.Tests.no_proposal
#print axioms JsProof.Test262.DynamicDormant.Program.exact
#print axioms JsProof.Test262.DynamicDormant.measured
