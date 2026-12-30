import Test262SmCloseAction

/-!
The iterator factory can be reused across trials. The distinct generator names prevent accidental aliasing. Source length is bounded by eight independent trials with at most 31 extra counter checks or pulls per trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClose
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight booleanToken textToken numberToken)
open SmDelegate (need eqCheck endCheck)
open YieldDelegate (Method)

def endTrial := take [.rc,.word "test",.lp,.rp,.semi]

def rest : List (String × String) → Factory → Tokens → Option Program
  | [],_,ts => do
    let [] ← endTrial ts | none
    pure []
  | (name,result)::names,current,ts => do
    if let some [] := endTrial ts then
      pure []
    else
      let (f,ts) := (factory ts).getD (current,ts)
      let (xs,ts) ← trial name result f ts
      let tail ← rest names f ts
      pure (xs ++ tail)

def parse (ts : Tokens) : Option Program := do
  let (f,ts) ← factory (← head ts)
  let (xs,ts) ← trial "g1" "v1" f (← generator ts)
  let more ← rest [("g2","v2"),("g3","v3"),("g4","v4"),("g5","v5"),("g6","v6"),("g7","v7"),
    ("g8","v8")] f ts
  pure (xs ++ more)

end JsProof.Test262.SmClose
