import Test262SwitchMatchCases

/-!
Parse a complete nonempty series of strict comparisons. The alternate form introduces a fresh numeric x only after checking the call. The throw message contains another syntactically checked call, unreachable exactly when the corresponding assertion passed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchMatch
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start textToken booleanToken)
open ForInGuard (ne)

def failure (x n : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← start "throw" ts
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  let (_,ts) ← entry x n (← take [.plus,.word "SwitchTest",.lp] ts)
  take [.rp,.rp,.semi] ts

def direct (x n : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let (arg,ts) ← entry x n (← take [.word "if",.lp,.bang,.lp,.word "SwitchTest",.lp] ts)
  let (want,ts) ← natural (← take [.rp,.same] ts)
  let ts ← failure x n (← take [.rp,.rp,.lc] ts)
  pure (⟨arg,want,false⟩,← take [.rc] ts)

def saved (ts : Tokens) : Option Probe := do
  let (arg,ts) ← entry false false
    (← take [.word "var",.word "x",.eq,.word "SwitchTest",.lp] ts)
  let (want,ts) ← natural (← take [.rp,.semi,.word "if",.lp,.word "x",ne] ts)
  let [] ← failure false false (← take [.rp] ts) | none
  pure ⟨arg,want,true⟩

def probes (x n : Bool) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | k+1,ts => do
    let (p,ts) ← direct x n ts
    pure (p::(← probes x n k ts))

def parse (ts : Tokens) : Option Program := do
  let (box,ts) ← if let some tail := take [.word "var",.word "x",.eq] ts then do
      let (v,tail) ← newNumber tail
      pure (some v,← take [.semi] tail)
    else pure (none,ts)
  let ts ← take [.word "function",.word "SwitchTest",.lp,.word "value",.rp,.lc,
    .word "var",.word "result",.eq] ts
  let (init,ts) ← natural ts
  let (cs,ts) ← casesOf box.isSome (clause box.isSome) 16 false (← head (← take [.semi] ts))
  guard (!cs.isEmpty)
  let ts ← take [.word "result",.semi,.rc] (← start "return" ts)
  let (coerce,ts) ← if let some tail := take [.word "var",.word "n",.eq,.word "Number",.lp] ts then do
      let (b,tail) ← booleanToken tail
      pure (some b,← take [.rp,.semi] tail)
    else pure (none,ts)
  let ps ← if let some p := saved ts then do
      guard (box.isNone && coerce.isNone)
      pure [p]
    else probes box.isSome coerce.isSome 20 ts
  guard (!ps.isEmpty)
  pure ⟨box,coerce,⟨init,cs⟩,ps⟩

end JsProof.Test262.SwitchMatch
