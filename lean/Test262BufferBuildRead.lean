import Test262BufferBuildSyntax

/-!
No automatic semicolon insertion is allowed after return or throw, even inside a
comment. Consume each log argument and view index, and bind the whole expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBuild
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take family ascii finish value field same)


namespace Read

def failExpression (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩ :: r ← take [.word "throw"] ts | none
  take [.word "Test262Error",.lp,.rp,.semi] r

def usesLength (x : Build.Atom) (name : String) (ts : Tokens) : Option Program := do
  let (e,r) ← beginThrows ts
  let (s,r) ← kind (← take [.word "new"] r)
  let [] ← finish (← take [.word name,.rp,.semi,.rc] r) | none
  return [⟨{shared := s,length := x},.error e⟩]

def abrupt (ts : Tokens) : Option Program := do
  if let some t := take [.word "var",.word "s",.eq,.word "Symbol",.lp,.rp,.semi] ts then
    return ← usesLength .symbol "s" t
  let r ← take [.word "var",.word "len",.eq,.lc,.word "valueOf",.colon,
    .word "function",.lp,.rp,.lc] ts
  usesLength .throwing "len" (← take [.rc,.rc,.semi] (← failExpression r))

def applyOptions (o : Build.Options) (ts : Tokens) :
    Option (Build.Request × Build.Error × Tokens) := do
  let (e,r) ← beginThrows ts
  let (s,r) ← kind (← take [.word "new"] r)
  let r ← finish (← take [.number 0,.comma,.word "options",.rp,.semi,.rc] r)
  return ({shared := s,length := .primitive (.number (.ofNat 0)),options := o},e,r)

def poisoned (ts : Tokens) : Option Program := do
  let r ← take [.word "var",.word "options",.eq,.lc,.word "get",.word "maxByteLength",
    .lp,.rp,.lc] ts
  let r ← take [.rc,.rc,.semi] (← failExpression r)
  let (req,e,[]) ← applyOptions .poisoned r | none
  return [⟨req,.error e⟩]

def method (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.lc,false⟩ :: r ← take [.word name,.colon,.word "function",.lp,.rp,.lc,.word "log",.dot,
    .word "push",.lp,.str (ascii name),.rp,.semi,.word "return"] ts | none
  take [.rc,.semi,.rc] r

def item (i : Nat) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str msg,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "log",.lb,.number i,.rb,.comma] ts | none
  return (msg,← finish r)

def nonPrimitive (ts : Tokens) : Option Program := do
  let r ← take [.word "var",.word "log",.eq,.lb,.rb,.semi,.word "var",.word "options",
    .eq,.lc,.word "maxByteLength",.colon,.lc] ts
  let r ← method "toString" r
  let r ← method "valueOf" (← take [.comma] r)
  let (req,.type,r) ← applyOptions (.field .nonPrimitive) (← take [.rc,.rc,.semi] r) | none
  let ⟨.number len,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "log",.dot,.word "length",.comma] r | none
  let (a,r) ← item 0 (← finish r)
  let (b,[]) ← item 1 r | none
  return [⟨req,.log len a b⟩]

def bytesRead : Nat → Tokens → Option (List (Nat × Nat))
  | 0, _ => none
  | fuel+1, ts => do
    let ⟨.number i,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "view",.dot,.word "getUint8",.lp] ts | none
    let ⟨.number n,_⟩ :: r ← take [.rp,.comma] r | none
    let r ← finish r
    if r.isEmpty then return [(i,n)]
    return (i,n) :: (← bytesRead fuel r)

def zeros (ts : Tokens) : Option Program := do
  let r ← take [.word "var",.word "view",.eq,.word "new",.word "DataView",.lp,.word "new"] ts
  let (s,⟨.number n,_⟩ :: r) ← kind r | none
  let xs ← bytesRead 16 (← take [.rp,.rp,.semi] r)
  return [⟨{shared := s,length := .primitive (.number (.ofNat n))},.bytes xs⟩]

end Read

def parse (ts : Tokens) : Option Program := Read.repeated 12 ts <|> Read.abrupt ts <|>
  Read.poisoned ts <|> Read.nonPrimitive ts <|> Read.zeros ts

end JsProof.Test262.BufferBuild
