import Test262IntlCanonicalPowerSyntax

/-!
The newline ending the property definition is checked before ASI.
The throw-on-second-call object is constructed afresh and uses the
same count variable in the comparison and postfix increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
open IntlConstruction.Read (assertion)
open IntlCanonical.Read (callee)
namespace Read
def power : List Lexeme := binding ++ [.lc,.word "length",.colon,.minus,.word "Math",.dot,
  .word "pow",.lp,.number 2,.comma,.number 32,.rp,.plus,.number 1,.rc,.semi]

def exit (ts : Tokens) : Option Tokens := do
  let t ← take (power ++ getter "0" ++ [.word "throw"]) ts
  let ⟨.str _,_⟩::t ← sameLine t [.word "new",.word "Error",.lp] | none
  let t ← take [.rp,.semi,.rc,.rc,.rp] t
  let ⟨_,true⟩::_ := t | none
  let ([],t) ← compare t | none
  return t

def count (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "count",.eq,.number 0,.semi,.word "var",.word "locs",
    .eq,.lc,.word "get",.word "length",.lp,.rp,.lc,.word "if",.lp,.word "count"] ts
  let t ← sameLine t [.increment,.word ">",.number 0,.rp,.word "throw"]
  let t ← sameLine t [.number 42,.semi,.word "return"]
  sameLine t ([.number 0,.semi,.rc,.rc,.semi] ++ binding ++ callee ++ [.lp,.word "locs",.rp,.semi] ++
    assertion ++ [.word "locales",.dot,.word "length",.comma,.number 0,.rp,.semi])
end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.getterRows ts
  let [] ← Read.count (← Read.exit t) | none
  return p
end JsProof.Test262.IntlCanonicalPower
