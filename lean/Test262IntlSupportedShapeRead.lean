import Test262IntlSupportedShapeSyntax

/-!
Require the complete descriptor comparisons, the less-than guard
and the prefix increment. No optional restoration argument is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedShape
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (service ascii)
open PromiseMethod (take)

namespace Read
def forEach : List Lexeme := [.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,
  .word "i",.word "#lt",.word "result",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc]
def verify : List Lexeme := [.word "verifyProperty",.lp,.word "result",.comma]
def attributes (flag : String) : List Lexeme := [.str (ascii "enumerable"),.colon,.word flag,
  .comma,.str (ascii "configurable"),.colon,.word flag,.comma,.rc,.rp,.semi]

def properties (ts : Tokens) : Option Program := do
  let (s,t) ← service (← take [.word "const",.word "result",.eq] ts)
  let t ← inspect (← take (method ++ [.lp,.str (ascii "en"),.rp,.semi]) t)
  let t ← take ([.word "assert",.dot,.word "notSameValue",.lp,.word "result",.dot,.word "length",
    .comma,.number 0,.rp,.semi] ++ forEach) t
  let t ← take (verify ++ [.word "String",.lp,.word "i",.rp,.comma,.lc,.str (ascii "writable"),
    .colon,.word "true",.comma] ++ attributes "true") t
  let [] ← take ([.rc] ++ verify ++ [.str (ascii "length"),.comma,.lc] ++ attributes "false") t | none
  return .properties s
end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "const",_⟩::_ := ts then return ← Read.properties ts
  Read.specific ts
end JsProof.Test262.IntlSupportedShape
