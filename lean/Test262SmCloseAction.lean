import Test262SmCloseFactory

/-!
Every trial allocates its generator, suspends once, sends one directional request and checks an ordered list of counters or later pulls. The arrow and ordinary callback forms are not interchangeable at a line terminator.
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

def send (name : String) (ts : Tokens) : Option (Method × Values.Text × Tokens) := do
  let ⟨.word method,_⟩::ts ← take [.word name,.dot] ts | none
  let how ← match method with
    | "return" => some Method.leave
    | "throw" => some Method.raise
    | _ => none
  let (arg,ts) ← textToken (← take [.lp] ts)
  pure (how,arg,← take [.rp] ts)

def probe (name : String) (ts : Tokens) : Option (Command × Tokens) := do
  let thrown := take [.word "assertThrowsValue",.lp] ts
  let ts ← if thrown.isSome then thrown else
    take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] ts
  let (how,arg,ts) ← if let some after := take [.word "function",.lp,.rp,.lc] ts then do
      let (how,arg,t) ← send name after
      pure (how,arg,← take [.semi,.rc] t)
    else do
      let after ← take [.arrow] (← tight (← take [.lp,.rp] ts))
      send name after
  if thrown.isSome then
    let (want,ts) ← textToken (← take [.comma] ts)
    pure (.call how (some arg) (.thrown want),← endCheck ts)
  else
    let ts ← if let some tail := take [.comma] ts then do
      let (_,tail) ← textToken tail
      pure tail
      else pure ts
    pure (.call how (some arg) .type,← endCheck ts)

def retaining (name result : String) (ts : Tokens) : Option (Command × Tokens) := do
  let (how,arg,ts) ← send name (← take [.word "var",.word result,.eq] ts)
  let ts ← eqCheck (← take [.semi] ts)
  let (b,ts) ← booleanToken (← take [.word result,.dot,.word "done",.comma] ts)
  let ts ← eqCheck (← endCheck ts)
  let (x,ts) ← textToken (← take [.word result,.dot,.word "value",.comma] ts)
  pure (.call how (some arg) (.fields b x),← endCheck ts)

def ignored (name : String) (ts : Tokens) : Option (Command × Tokens) := do
  let (how,arg,ts) ← send name ts
  pure (.call how (some arg) .normal,← take [.semi] ts)

def readCount (ts : Tokens) : Option (Command × Tokens) := do
  let ⟨.word counter,_⟩::⟨.comma,_⟩::ts ← eqCheck ts | none
  let how ← match counter with
    | "nextCalled" => some Method.next
    | "returnCalled" => some Method.leave
    | "throwCalled" => some Method.raise
    | _ => none
  let bump := take [.increment] ts
  let ts ← take [.word (count how ++ "Expected"),.rp,.semi] (bump.getD ts)
  pure (.equal how bump.isSome,ts)

def pull (name : String) :=
  take [.word name,.dot,.word "next",.lp,.rp,.semi]

def tailCalls (name : String) : Nat → Tokens → Option (Program × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (check,ts) := readCount ts then
      let (xs,ts) ← tailCalls name n ts
      pure (check::xs,ts)
    else if let some ts := pull name ts then
      let (xs,ts) ← tailCalls name n ts
      pure (.call .next none .normal :: xs,ts)
    else pure ([],ts)

def trial (gen result : String) (f : Factory) (ts : Tokens) : Option (Program × Tokens) := do
  let ts ← pull gen (← take [.word "var",.word gen,.eq,.word "y",.lp,.rp,.semi] ts)
  let (action,ts) ← probe gen ts <|> retaining gen result ts <|> ignored gen ts
  let (check,ts) ← readCount ts
  let (more,ts) ← tailCalls gen 32 ts
  pure (.create f :: .call .next none .normal :: action :: check :: more,ts)

end JsProof.Test262.SmClose
