import Test262RelationBrandRead

/-!
A Script function named await is an ordinary global binding here. No async or module grammar is active. A binding named yield requires the non-strict reader. Generator bodies require a parenthesized bare yield and the first next must precede argument construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

namespace Read

def introC (t : Tokens) := do
  field (← take [.word "class",.word "C",.lc] t)

def named (ts : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word "value",.semi,.word "function",.word "await",.lp,.rp,.lc] ts
  let t ← take [.word "value",.semi,.rc] (← afterReturn t)
  let t ← take [.word "static",.word "isNameIn",.lp,.rp,.lc] (← introC t)
  take [.word "in",.word "await",.lp,.word "null",.rp,.semi,.rc,.rc]
    (← hidden "field" (← afterReturn t))

def assigned (awaitName : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word (if awaitName then "value" else "yield"),.eq] ts
  let (arg,t) ← if awaitName then instanceOf ["C"] t <|> literal t else literal t
  let t ← same (← take [.semi] t)
  let t ← if awaitName then take [.word "C",.dot,.word "isNameIn",.lp,.rp] t
    else take [.str [],.word "in",.lp,.word "yield",.rp] t
  let (v,t) ← result t
  pure (.answer arg v,t)

def pair (awaitName : Bool) (ts : Tokens) : Option Program := do
  let (a,t) ← assigned awaitName ts
  let (b,[]) ← assigned awaitName t | none
  pure ⟨if awaitName then .ordinaryAwait else .ordinaryYield,[a,b]⟩

def generator (ts : Tokens) : Option (Bool × Tokens) := do
  let (priv,t) ← match ts with
    | .basic ⟨.word "function",_⟩::t => some (false,t)
    | t => do pure (true,← take [.word "static"] (← introC t))
  let t ← afterReturn (← take [.star,.word "isNameIn",.lp,.rp,.lc] t)
  let t ← if priv then hidden "field" t else take [.str []] t
  let t ← take [.word "in",.lp,.word "yield",.rp,.semi,.rc] t
  pure (priv,← if priv then take [.rc] t else some t)

def generatorCall (priv : Bool) (name : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "let",.word name,.eq] ts
  let t ← if priv then take [.word "C",.dot] t else some t
  let t ← take [.word "isNameIn",.lp,.rp,.semi,.word name,.dot,.word "next",.lp,.rp,.semi] t
  let t ← take [.word name,.dot,.word "next",.lp] (← same t)
  let (arg,t) ← if priv then instanceOf ["C"] t <|> literal t else literal t
  let t ← take [.rp,.dot,.word "value"] t
  let (expected,t) ← result t
  pure (.answer arg expected,t)

def sequence (ts : Tokens) : Option Program := do
  let (priv,t) ← generator ts
  let (a,t) ← generatorCall priv "iter1" t
  let (b,[]) ← generatorCall priv "iter2" t | none
  pure ⟨.iterator priv,[a,b]⟩

end Read

def parse (ts : Tokens) : Option Program :=
  Read.present ts <|> Read.sequence ts <|> (do Read.pair true (← Read.named ts))

def parseSloppy (ts : Tokens) : Option Program := do
  Read.pair false (← Read.take [.word "var",.word "yield",.semi] ts)

end JsProof.Test262.RelationBrand
