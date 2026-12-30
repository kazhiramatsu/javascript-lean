import Test262IntlSupportedEmptyRead

/-!
The extracted function is invoked through .call with each of nine
receivers. The two constructor references in the array must resolve
to the same constructor as the selected method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedEmpty
open Values Objects


namespace Read
open PromiseMethod (take)
open IntlReject.Read (endpoint)
open IntlConstruction.Read (assertion ascii)

def receiver (ts : Tokens) : Option Program := do
  let ⟨.word id,_⟩::t ← take [.word "const"] ts | none
  guard (id = "supportedLocalesOf" ∨ id = "fn")
  let (s,t) ← endpoint (← take [.eq] t)
  guard s.supportedLocales
  let t ← take [.semi] t
  let t ← if id = "fn" then some t else take (assertion ++ [.word "typeof",.word id,
    .comma,.str (ascii "function"),.rp,.semi]) t
  let t ← take [.word "const",.word "thisValues",.eq,.lb,.word "undefined",.comma,
    .word "null",.comma,.word "true",.comma,.str [],.comma,.word "Symbol",.lp,.rp,
    .comma,.number 1,.comma,.lc,.rc,.comma] t
  let t ← take (name s.owner ++ [.comma] ++ name s.owner ++ [.dot,.word "prototype",
    .comma,.rb,.semi]) t
  let t ← take [.word "for",.lp,.word "const",.word "thisValue",.word "of",.word "thisValues",
    .rp,.lc,.word "const",.word "result",.eq,.word id,.dot,.word "call",.lp,.word "thisValue",
    .rp,.semi] t
  let [] ← take (testArray ++ [.word "result"] ++ isArrayResult ++ [.rp,.semi,.rc]) t | none
  return ⟨s.owner,.receivers⟩
end Read

def parse (ts : Tokens) : Option Program := Read.direct ts <|> Read.receiver ts
end JsProof.Test262.IntlSupportedEmpty
