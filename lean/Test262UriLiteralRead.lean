import Test262UriLiteralRun

/-!
Three complete Script families. A repeated call in an unchosen arm must still use the same built-in and argument. Callback names cannot shadow the built-in, harness or error constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriLiteral
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open UriReject (Ready native)
open ErrorFamily (World Message)

open JsProof.Test262.Runtime (Lexeme Tokens)
open UriReject.Read (Words Parser keeping checkResult)
open BufferSlots.Read (take)
open NumericBinding.Read (fail message)
open UriBinding.Read (named)

namespace Read

def call (ts : Tokens) : Option (Native × Text × Tokens) := do
  let (k,ts) ← named ts
  let (s,ts) ← message (← take [.lp] ts)
  return (k,s,← take [.rp] ts)

def repeated (k : Native) (s : Text) (ts : Tokens) : Option (Alternate × Tokens) := do
  let (rk,rs,ts) ← call ts
  guard (rk = k ∧ rs = s)
  let (front,ts) ← message (← take [.word "!=="] ts)
  if let some ts := take [.plus] ts then
    let (rest,ts) ← message ts
    return (.lowerTail front rest,← take [.dot,.word "toLowerCase",.lp,.rp] ts)
  return (.literal front,ts)

def alternate (k : Native) (s : Text) (ts : Tokens) : Option (Alternate × Tokens) := do
  if let some ts := take [.lp,.lp] ts then
    let (x,ts) ← repeated k s ts
    return (x,← take [.rp,.rp] ts)
  if let some ts := take [.lp] ts then
    let (x,ts) ← repeated k s ts
    return (x,← take [.rp] ts)
  repeated k s ts

def equal (ts : Tokens) : Option (Row × Tokens) := do
  let ts ← take [.word "if",.lp] ts
  let grouped := take [.lp] ts
  let (k,s,ts) ← call (grouped.getD ts)
  let (expected,ts) ← message (← take [.word "!=="] ts)
  let (also,ts) ← if grouped.isSome then do
    let (x,ts) ← alternate k s (← take [.rp,.both] ts)
    pure (some x,ts)
  else pure (none,ts)
  let ts ← take [.rp,.lc] ts
  return (⟨k,s,.equal expected also⟩,← take [.rc] (← fail [] ts))

def attempt (ts : Tokens) : Option (Row × Tokens) := do
  let (k,s,ts) ← call (← take [.word "try",.lc] ts)
  let ts ← take ([.semi] ++ UriReject.Read.failure ++
    [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,.word "e",
      .word "instanceof",.word "URIError",.rp,.word "!==",.word "true",.rp,.lc] ++
    UriReject.Read.failure ++ [.rc,.rc]) ts
  return (⟨k,s,.catchInstance⟩,ts)

def callback (ts : Tokens) : Option (Row × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "URIError",
    .comma,.word "function"] ts
  let ⟨.word name,_⟩::ts := ts | none
  guard (["CHECK1","CHECK2","CHECK3","CHECK4","CHECK5"].contains name)
  let (k,s,ts) ← call (← take [.lp,.rp,.lc] ts)
  let (_,ts) ← message (← take [.semi,.rc,.comma] ts)
  return (⟨k,s,.assertConstructor⟩,← take [.rp,.semi] ts)

def stop (catching : Bool) (ts : Tokens) : Option Unit := do
  if catching then
    let [] ← take [.rc] (← fail [] (← take checkResult ts)) | none
    pure ()
  else guard ts.isEmpty

def rows (row : Parser Row) (catching : Bool) : Nat → Tokens → Option Program
  | 0,_ => none
  | n+1,ts => do
    if let some () := stop catching ts then return []
    let (x,ts) ← row ts
    return x :: (← rows row catching n ts)

end Read

def lex := UriReject.lex

def parse (ts : Tokens) : Option Program := do
  let p ← if let some ts := take keeping ts then Read.rows Read.attempt true (ts.length+1) ts
    else if let some _ := take [.word "assert"] ts then Read.rows Read.callback false (ts.length+1) ts
    else Read.rows Read.equal false (ts.length+1) ts
  guard (!p.isEmpty)
  return p

end JsProof.Test262.UriLiteral
