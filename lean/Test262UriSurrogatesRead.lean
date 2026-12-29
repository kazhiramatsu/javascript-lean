import Test262UriSurrogatesRun

/-!
Recognise either one failing call or all calls indexed through a dense table. Continue must retain its exact target. Assignment, update and diagnostic arms use the original bindings and delimiters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriSurrogates
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriReject (Ready Repeated)
open ErrorFamily (World)
open Arrays (maxLength slot)

open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open UriReject.Read (loop errorBody handler Words)
open NumericUnits.Read (afterLoop increment)

namespace Read

def setup : Words :=
  [.word "var",.word "errorCount",.eq,.number 0,.semi,.word "var",.word "count",
    .eq,.number 0,.semi,.word "var",.word "indexP",.semi,.word "var",.word "indexO",
    .eq,.number 0,.semi]

def table : Words := [.word "var",.word "chars",.eq,.lb]

def entries : Nat → Tokens → Option (Text × Tokens)
  | n+1,⟨.number u,_⟩::⟨.comma,_⟩::ts => do
    let (us,ts) ← entries n ts
    return (u::us,ts)
  | _+1,⟨.number u,_⟩::⟨.rb,_⟩::⟨.semi,_⟩::ts => some ([u],ts)
  | _,_ => none

def inner (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "res",.eq,.word "true",.semi,
    .word "for",.lp,.word "var",.word "indexC",.eq,.number 0,.semi,.word "indexC",
    .word "<",.word "chars",.dot,.word "length",.semi,.word "indexC"] ts
  NumericSpaces.Read.post ts

def encoder : Tokens → Option (Mode × Tokens)
  | ⟨.word "encodeURI",_⟩::ts => some (.uri,ts)
  | ⟨.word "encodeURIComponent",_⟩::ts => some (.component,ts)
  | _ => none

def argument : Tokens → Option (Shape × Tokens)
  | ⟨.word "index",_⟩::⟨.comma,_⟩::⟨.number v,_⟩::ts => some (.suffix v,ts)
  | ⟨.number v,_⟩::⟨.comma,_⟩::⟨.word "index",_⟩::ts => some (.prefixUnit v,ts)
  | ⟨.word "index",_⟩::ts => some (.unit,ts)
  | _ => none

def test (ts : Tokens) : Option (Mode × Tokens) := do
  let (m,ts) ← encoder (← take [.word "try",.lc] ts)
  return (m,← take [.lp,.word "String",.dot,.word "fromCharCode",.lp] ts)

def noTable (ts : Tokens) : Option (Mode × Shape) := do
  let (m,ts) ← test ts
  let (s,ts) ← argument ts
  let ts ← take (.rp::handler) ts
  let ts ← errorBody "index" ts
  let [] ← afterLoop (← take [.rc] ts) | none
  return (m,s)

def hasTable (xs : Text) (ts : Tokens) : Option (Mode × Shape) := do
  let (m,ts) ← test (← inner ts)
  let ts ← take ([.word "index",.comma,.word "chars",.lb,.word "indexC",.rb,.rp] ++ handler ++
    [.word "res",.eq,.word "false",.semi,.rc,.word "if",.lp,.word "res",
     .word "!==",.word "true",.rp,.lc]) ts
  let ts ← errorBody "index" ts
  let [] ← afterLoop (← take [.rc,.rc] ts) | none
  return (m,.table xs)

end Read

def lex := UriReject.lex

def parse (ts : Tokens) : Option Program := do
  let (chars,ts) ← if let some ts := take Read.table ts then do
    let (xs,ts) ← Read.entries (ts.length+1) ts
    pure (some xs,ts)
  else pure (none,ts)
  let (lo,hi,ts) ← loop "index" "<=" (← take Read.setup ts)
  let ts ← increment "count" ts
  let (m,shape) ← match chars with
    | some xs => Read.hasTable xs ts
    | none => Read.noTable ts
  return ⟨m,lo,hi,shape⟩

end JsProof.Test262.UriSurrogates
