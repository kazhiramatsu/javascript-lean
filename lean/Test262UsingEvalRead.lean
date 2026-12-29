import Test262UsingEvalInner
import Test262UsingConstantRead

/-!
Only a direct, unshadowed eval call is admitted. Keep the decoded input in the proposal and consume the callback's closing brace, which allows ASI for the final call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingEval
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

open AsyncFromSync (take textToken)

def parse (t : Tokens) : Option Program := do
  let body := UsingScope.Read.asyncHead t
  let a := body.isSome
  let t ← UsingConstant.Read.assertion a "SyntaxError" (body.getD t)
  let (x,t) ← textToken (← take [.word "eval",.lp] t)
  let t ← take [.rp] t
  let [] ← UsingConstant.Read.endAssertion a ((take [.semi] t).getD t) | none
  return ⟨a,x⟩
end JsProof.Test262.UsingEval
