import Test262DynamicOptionForm
import Test262DynamicOptionIdentity

/-!
A complete Script with one default observation per namespace. Every next call and every observation of a local must refer to its declared binding. The generator check occurs between the two next calls. In the async expression both restricted line breaks are checked. The receiver after Promise.all is indexed, with the indices retained in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load.Read
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name sameLine)
open Fault.Read (secondThen)

abbrev Parse (α : Type) := Tokens → Option (α × Tokens)

def prefixCall (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str path,_⟩ :: rest ← take [.word "import",.lp] ts | none
  return (path,← take [.comma] rest)

def checkDefault (x : String) (index : List Lexeme) (ts : Tokens) : Option (Number × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word x] ts
  let ⟨.number n,_⟩ :: t ← take [.dot,.word "default",.comma] (← take index t) | none
  return (.ofNat n,← take [.rp,.semi] t)

def handler (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.dot,.word "then",.lp,.word "function",.lp] ts)
  return (x,← take [.rp,.lc] t)

def endHandler (ts : Tokens) : Option Tokens := do
  secondThen (← take [.rc,.rp] ts)

def observe (ts : Tokens) : Option (Number × Tokens) := do
  let (x,t) ← handler ts
  let (n,t) ← checkDefault x [] t
  return (n,← endHandler t)

def finish (form : Form) (path : Text) (ts : Tokens) : Option Program := do
  let (n,[]) ← observe ts | none
  return ⟨form,path,n⟩

def plain (ts : Tokens) : Option Program := do
  let (path,t) ← prefixCall ts
  if let some more := take [.rp] t then return ← finish .omitted path more
  finish .plain path (← take [.lc,.rc,.comma,.rp] t <|> take [.lc,.rc,.rp] t)

def awaitName (ts : Tokens) : Option Program := do
  let (path,t) ← prefixCall (← take [.word "function",.word "await",.lp,.rp,.lc,.rc] ts)
  finish .awaitName path (← take [.word "await",.lp,.word "undefined",.rp,.rp] t)

def yieldName (ts : Tokens) : Option Program := do
  let (path,t) ← prefixCall (← take [.word "var",.word "yield",.semi] ts)
  finish .yieldName path (← take [.word "yield",.rp] t)

def initializerLoop (ts : Tokens) : Option Program := do
  let (p,t) ← name (← take [.word "var"] ts)
  let (path,t) ← prefixCall (← take [.semi,.word "for",.lp,.word p,.eq] t)
  let t ← take [.str (ascii "test262"),.word "in",.lc,.rc,.word "||",.word "undefined",.rp] t
  finish .initialize path (← take [.semi,.word "false",.semi,.rp,.semi,.word p] t)

def yielding (ts : Tokens) : Option Program := do
  let (p,t) ← name (← take [.word "var"] ts)
  let (it,t) ← name (← take [.semi,.word "var"] t)
  guard (it != p)
  let t ← take [.eq,.lp,.word "function",.star,.lp,.rp,.lc,.word p,.eq] t
  let (path,t) ← prefixCall t
  let t ← take [.word "yield",.rp,.semi,.rc,.lp,.rp,.rp,.semi] t
  let next : List Lexeme := [.word it,.dot,.word "next",.lp,.rp,.semi]
  let t ← take next t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word p,.comma,.word "undefined",
    .rp,.semi] t
  finish .yielding path (← take [.word p] (← take next t))

def awaiting (ts : Tokens) : Option Program := do
  let t ← take [.lp,.word "async"] ts
  guard (sameLine t)
  let t ← take [.word "function",.lp,.rp,.lc,.word "return"] t
  guard (sameLine t)
  let (path,t) ← prefixCall t
  finish .awaiting path (← take [.word "await",.word "undefined",.rp,.semi,.rc,.lp,.rp,.rp] t)

def pair (ts : Tokens) : Option Program := do
  let (path,t) ← prefixCall (← take [.word "Promise",.dot,.word "all",.lp,.lb] ts)
  let (other,t) ← prefixCall (← take [.lc,.rc,.rp,.comma] t)
  let t ← take [.lc,.word "with",.colon,.word "undefined",.rc,.rp,.comma,.rb,.rp] t
  let (x,t) ← handler t
  let (a,t) ← checkDefault x [.lb,.number 0,.rb] t
  let (b,t) ← checkDefault x [.lb,.number 1,.rb] t
  let [] ← endHandler t | none
  return ⟨.both other b,path,a⟩

end JsProof.Test262.DynamicOption.Load.Read
