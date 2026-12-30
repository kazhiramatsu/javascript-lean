import Test262IntlCanonicalReturnSyntax

/-!
The descriptor helper mutates its first argument. Require a fresh
call at all three sites, and an explicit post-check on length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlConstruction.Read (ascii)
open PromiseMethod (take message)

namespace Read
def help (k : Lexeme) : List Lexeme := result ++ [.word "locales",.rp,.semi,
  .word "verifyProperty",.lp,.word "result",.comma,k,.comma,.lc,.word "value",.colon]

def flags (enabled : String) : List Lexeme :=
  [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,.word enabled,
   .comma,.word "configurable",.colon,.word enabled,.comma,.rc,.rp,.semi]

def descriptor (a b : Text) (ts : Tokens) : Option Program := do
  let ⟨.str x,_⟩::t ← take ([.word "var"] ++ help (.number 0)) ts | none
  let ⟨.str y,_⟩::t ← take (flags "true" ++ help (.number 1)) t | none
  let t ← take (flags "true" ++ help (.str (ascii "length")) ++ [.number 2] ++
    flags "false" ++ member "length" ++ [.eq,.number 42,.semi]) t
  let t ← compare t (member "length") [.number 42]
  let t ← take ([.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ++ member "length" ++ [.eq,.str (ascii "Leo"),.semi,.rc]) t
  let [] ← message t | none
  return .descriptor a b x y
end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "Array",_⟩::_ := ts then return ← Read.poison ts
  let (xs,t) ← IntlCanonical.Read.array (← take Read.declare ts)
  let t ← take [.semi] t
  match xs with
  | [a] => Read.identity a t
  | [a,b] => Read.descriptor a b t
  | _ => none
end JsProof.Test262.IntlCanonicalReturn
