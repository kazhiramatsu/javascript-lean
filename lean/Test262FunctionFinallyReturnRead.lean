import Test262FunctionFinallyReturnSyntax

/-! Each new closure replaces the declared variable f before its only observation. No free mutable variables are admitted in the body. All labels are checked regardless of reachability. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)
open JsProof.Test262.Runtime (Lexeme Tokens)

def readOne (ts : Tokens) : Option (Case × Tokens) := do
  let t ← take [.word "f",.eq,.word "function",.lp,.rp,.lc] ts
  let (s,t) ← statement 24 false t
  guard (s.valid false false)
  let (n,t) := match t with
    | ⟨.word "return",_⟩::⟨.number n,false⟩::⟨.semi,_⟩::tail => (some n,tail)
    | _ => (none,t)
  let t ← close (← take [.rc] t)
  let (z,t) ← direct t <|> handler t
  return (⟨⟨s,n⟩,z⟩,t)

def read : Nat → Tokens → Option Program
  | 0,_ => none
  | i+1,ts => do
    let (c,t) ← readOne ts
    if t.isEmpty then return [c]
    return c::(← read i t)

def parse (ts : Tokens) : Option Program := do read 32 (← take [.word "var",.word "f",.semi] ts)

end JsProof.Test262.FunctionFinallyReturn
