import Test262FunctionLiteralClosureParse

/-! A successful lexical and assertion check supplies the environment, references and the relevant observations, including the signed-zero-sensitive numeric comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)
open FunctionHeritage (take tight startOf assertion)

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | named pick expected =>
    have eq : kind pick = expected := of_decide_eq_true ok
    subst expected
    exact captures pick
  | callback p => exact observed (of_decide_eq_true ok)
  | literal p => exact compared (of_decide_eq_true ok)

end JsProof.Test262.FunctionLiteralClosure
