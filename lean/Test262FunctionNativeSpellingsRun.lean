import Test262FunctionNativeSpellingsRead

/-! Success and failure start with the same bound receiver. The
witness strings, rather than the Script's expected comparisons, choose
the test outcome. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

def Both (ts : List Target) :=
  ∀ opts, Observed opts ts (ts.map (fun t => candidate t opts false)) 0 (.passed ts.length) ∧
    Observed opts ts [candidate .anonymous opts true] 0 (.failed 0)

theorem alternatives {ts p} (read : parse ts = some p) : Both p := by
  rw [parses read]
  exact both

end JsProof.Test262.FunctionNativeSpellings
