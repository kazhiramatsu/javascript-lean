import Test262FunctionEarlyEvalHead

/-! Every assertion must be an ordinary call of assert.throws with
the unshadowed SyntaxError constructor and a parameterless arrow.
There is no line break before the outer arrow. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

structure Program where
  lead : Option Head
  requests : List Text
  deriving Lean.ToExpr

def setup (ts : Tokens) : Option (Option Head × Tokens) := do
  match ts with
  | ⟨.word "function",_⟩ :: _ =>
    let (h,xs) ← declaration ts
    return (some h,xs)
  | _ => return (none,ts)

def call : Tokens → Option (Text × Tokens)
  | ⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::
    ⟨.rp,_⟩::⟨.semi,_⟩::rest => some (s,rest)
  | ⟨.lc,_⟩::⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::
    ⟨.semi,_⟩::⟨.rc,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::rest => some (s,rest)
  | _ => none

def requests : Nat → Tokens → Option (List Text)
  | _, [] => some []
  | n+1, ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::⟨.lp,_⟩::
    ⟨.word "SyntaxError",_⟩::⟨.comma,_⟩::⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::ts => do
    let (s,tail) ← call ts
    guard (read s).isSome
    return s :: (← requests n tail)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let (lead,xs) ← setup ts
  let s::rest ← requests xs.length xs | none
  return ⟨lead,s::rest⟩

end JsProof.Test262.FunctionEarlyEval
