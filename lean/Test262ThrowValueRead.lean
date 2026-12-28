import Test262ThrowValueLex

/-!
Read actual operand and expectation expressions with distinct scopes. The right side of strict inequality is an atom or a parenthesized expression. Marker writes require an explicit declaration in the same complete Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowValue
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open ForInGuard (testError ne)
open JsProof.Values (Datum)

def define (ts : Tokens) : Option (Instruction × Tokens) := do
  let (name,ts) ← binding (← take [.word "var"] ts)
  let (x,ts) ← expression 5 (← take [.eq] ts)
  pure (.define name x,← finish ts)

def start (param : String) (ts : Tokens) : Option (Expr × Tokens) := do
  let ts ← tight (← take [.word "try",.lc,.word "throw"] ts)
  let (x,ts) ← expression 5 ts
  pure (x,← take [.semi,.rc,.word "catch",.lp,.word param,.rp,.lc] ts)

def guardClause (param : String) (ts : Tokens) : Option (Expr × Tokens) := do
  let (x,ts) ← atom (expression 5) (← take [.word "if",.lp,.word param,ne] ts)
  let ts ← testError [.plus,.word param] (← take [.rp] ts)
  pure (x,ts)

def sameClause (name : String) (ts : Tokens) : Option (Expr × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts
  let (x,ts) ← expression 5 ts
  let ts ← if let some tail := take [.comma] ts then do
    let (_,tail) ← textToken tail
    pure tail
  else pure ts
  pure (x,← take [.rp,.semi] ts)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  let (x,ts) ← start "e" ts
  if let some (y,tail) := guardClause "e" ts then
    pure (⟨x,y,.strict,none⟩,← take [.rc] tail)
  else
    let (y,tail) ← sameClause "e" ts
    pure (⟨x,y,.same,none⟩,← take [.rc] tail)

def series : Nat → Tokens → Option Program
  | 0,_ => none
  | n+1,ts => do
    if let some (k,tail) := define ts then pure (.more k (← series n tail))
    else
      let (t,tail) ← trial ts
      if tail.isEmpty then pure (.last t)
      else pure (.more (.attempt t) (← series n tail))

def mark (ts : Tokens) : Option Program := do
  let (initial,ts) ← literal (← take [.word "var",.word "inCatch",.eq] ts)
  let (x,ts) ← start "err" (← take [.semi] ts)
  let (y,ts) ← sameClause "err" ts
  let (v,ts) ← literal (← take [.word "inCatch",.eq] ts)
  let (.value expected,[]) ← sameClause "inCatch" (← take [.semi,.rc] ts) | none
  pure (.more (.define .flag (.value initial)) (.last ⟨x,y,.same,some (v,expected)⟩))

def parse (ts : Tokens) := mark ts <|> series ts.length ts

end JsProof.Test262.ThrowValue
