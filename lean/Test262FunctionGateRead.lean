import Test262FunctionGateCatch
import Test262Source

set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionGate

def lexAll (s : String) : Result Runtime.Tokens := do
  let cs := bytes s
  let some ts := Runtime.Lex.scan false (cs.length + 1) true cs
    | reject "syntax" "unsupported function gate syntax"
  return ts

theorem read_all {src ts} (lex : lexAll src = .ok ts) :
    Runtime.Lex.Scanned false true (bytes src) ts := by
  dsimp only [lexAll] at lex
  cases scan : Runtime.Lex.scan false ((bytes src).length + 1) true (bytes src) with
  | none => rw [scan] at lex; cases lex
  | some us =>
    rw [scan] at lex
    cases lex
    exact Runtime.Lex.scan_sound scan

end JsProof.Test262.FunctionGate
