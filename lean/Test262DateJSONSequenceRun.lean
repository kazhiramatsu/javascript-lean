import Test262DateJSONSequenceRead

/-! The bounded syntax consumes the complete body, including all flag and return-identity comparisons. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)
open JsProof.Test262.Runtime (Tokens Lexeme)

def sequence : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | n+1,ts => do
    let (rows,t) ← readStatement ts
    return rows ++ (← sequence n t)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← readHeader ts
  guard (!t.isEmpty)
  return ⟨p,← sequence 64 t⟩

end JsProof.Test262.DateJSONSequence
