import Test262IntlCompactRows

/-!
Check both receivers and the exact usage of the short and long bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompact
open Values Objects


open Intl.Compact
open Intl.Sign (Site)
open IntlExponent (Answer)
open PromiseMethod (take)
namespace Read

def step (w : Width) (ts : Tokens) : Option (Site × Tokens) := do
  let (loc,t) ← create w ts
  let rest ← take [.word "verifyFormatParts",.lp,.word (binding w),.dot,
    .word "formatToParts",.lp,.word "number",.rp,.comma,.word w.name,.comma,
    IntlSign.Read.template ("Compact " ++ w.name ++ ": ${number}"),.rp,.semi] t
  return (loc,rest)

def parts (ts : Tokens) : Option Program := do
  let t ← IntlExponent.start true ts
  let (results,mid) ← table arguments (← take [.word "const",.word "tests",.eq,.lb] t)
  let after ← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "number",.comma,
    .word "short",.comma,.word "long",.eq,.word "short",.rb,.word "of",.word "tests",.rp,.lc] mid
  let (loc,left) ← step .short after
  let (other,right) ← step .long left
  guard (loc = other)
  let [] ← take [.rc] right | none
  return ⟨true,loc,results⟩

def plain (ts : Tokens) : Option Program := do
  let (loc,t) ← create .short ts
  let (left,u) ← format .short arguments t
  let (other,v) ← create .long u
  guard (loc = other)
  let (right,[]) ← format .long arguments v | none
  return ⟨false,loc,left ++ right⟩

end Read

def parse : Tokens → Option Program
  | ts@(⟨.word "function",_⟩::_) => Read.parts ts
  | ts => Read.plain ts

end JsProof.Test262.IntlCompact
