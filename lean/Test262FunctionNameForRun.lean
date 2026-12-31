import Test262FunctionNameForExecute

/-! Complete the sequence of statements and their assertions in the non-strict Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

theorem verified {p} (ok : check p = true) : Verified p := checked checked_name ok

end JsProof.Test262.FunctionNameFor
