import Test262ForOfCloseObject

/-!
The parser consumes the entire declaration sequence, the iterable
factory, the driver statement and all observations. Every counter is
declared before use. Restricted productions preserve token line breaks.
The generator may be suspended inside a try or throw on its first next.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Close
open AsyncFromSync (take tight textToken)
open JsProof.Test262.Runtime (Lexeme)

def protectedGenerator (f : Fields) (ts : Tokens) : Option (Producer × Tokens) := do
  guard (f.has .starts && f.has .finalized)
  let ts ← addOne "startedCount" (← take valuesPrefix ts)
  let ts ← take [.word "try",.lc,.word "yield",.semi] ts
  let (inner,ts) ← poison ts
  let ts ← take [.rc,.word "finally",.lc] ts
  let ts ← addOne "finallyCount" ts
  let (after,ts) ← poison (← take [.rc] ts)
  pure (.protectedYield inner after,← produce "iterable" (← take [.rc] ts))

def setup (ts : Tokens) : Option ((Fields × Producer) × Tokens) := do
  match take [.word "var",.word "iterable",.eq,.lp,.word "function",.star,.lp,.rp,.lc] ts with
  | some tail =>
    let (err,ts) ← poison tail
    let ts ← take [.rc,.lp,.rp,.rp,.semi] ts
    let ts ← initializeVar "iterationCount" (.number 0) ts
    pure ((⟨[.loops],false⟩,.throwing err),ts)
  | none =>
    let (f,ts) ← declarations (ts.length+1) {} ts
    guard (f.has .loops)
    let (p,ts) ← if f.owner then objectCode f ts else protectedGenerator f ts
    pure ((f,p),ts)

def readProbe (fields : Fields) (ts : Tokens) : Option (Probe × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (field,ts) ← counter ts
  guard (fields.has field)
  let (n,ts) ← smallNumber (← take [.comma] ts)
  let (msg,ts) ← if let some tail := take [.comma] ts then do
    let (s,more) ← textToken tail
    pure (some s,more)
  else pure (none,ts)
  pure (⟨field,n,msg⟩,← take [.rp,.semi] ts)

def comparisons (f : Fields) : Nat → Reader (List Probe)
  | 0,_ => none
  | n+1,ts => do
    match readProbe f ts with
    | some (p,more) =>
      let (ps,tail) ← comparisons f n more
      pure (p :: ps,tail)
    | none => pure ([],ts)

def opening : Reader Surround
  | ⟨.word "L",_⟩ :: ts => do
    pure (.label,← take [.colon,.word "do",.lc] ts)
  | ⟨.lp,_⟩ :: ts => do pure (.invoke,← take method ts)
  | ⟨.word "try",_⟩ :: ts => do pure (.recover,← take [.lc] ts)
  | ⟨.word "assert",_⟩ :: ts => do
    let ts ← take [.dot,.word "throws",.lp] ts
    let (kind,tail) ← if let some more := take [.word "TypeError"] ts then
      some (Expect.typeError,more)
    else do pure (.test,← take [.word "Test262Error"] ts)
    pure (.expect kind,← take ([.comma] ++ method) tail)
  | ts => some (.top,ts)

def closing (scope : Surround) (ts : Tokens) : Option Tokens :=
  match scope with
  | .top => some ts
  | .label => take [.rc,.word "while",.lp,.word "false",.rp,.semi] ts
  | .invoke => take [.rc,.lp,.rp,.rp,.semi] ts
  | .recover => take ([.rc] ++ catchStart ++ [.rc]) ts
  | .expect _ => take [.rc,.rp,.semi] ts

def instruction (scope : Surround) : Reader Exit
  | ⟨.word "break",_⟩ :: ts => do pure (.stop none none,← semi ts)
  | ⟨.word "continue",_⟩ :: ts => do
    guard (scope = .label)
    pure (.next (some "L") none,← take [.word "L",.semi] (← tight ts))
  | ⟨.word "return",_⟩ :: ts => do
    guard (scope = .invoke)
    pure (.leave .undef,← semi ts)
  | ⟨.word "throw",_⟩ :: ts => do
    let ts ← tight ts
    match take [.number 0,.semi] ts with
    | some tail => pure (.raised (.thrownNumber 0),tail)
    | none =>
      let (err,ts) ← testError ts
      pure (.raised err,ts)
  | ts => some (blank,ts)

def read (ts : Tokens) : Option Plan := do
  let ((fields,source),ts) ← setup ts
  let (pre,ts) ← comparisons fields (ts.length+1) ts
  let (scope,ts) ← opening ts
  let ts ← if let some tail := head "x" "iterable" ts then some tail
    else head "_" "iterable" ts
  let (during,ts) ← comparisons fields (ts.length+1) ts
  let ts ← addOne "iterationCount" ts
  let (transfer,ts) ← instruction scope ts
  let ts ← closing scope (← take [.rc] ts)
  let (post,[]) ← comparisons fields (ts.length+1) ts | none
  guard (!post.isEmpty)
  pure ⟨source,pre,scope,during,transfer,post⟩

end JsProof.Test262.ForOf.Close
