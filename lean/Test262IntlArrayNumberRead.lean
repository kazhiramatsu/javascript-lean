import Test262ArrayLocaleElementsArgsRead
import ObjectIntlArrayNumberSettings

/-!
The declaration order, ambient helper call, and literal options matter. The single callback parameter receives the constructor, never the factory. The primitive reference is evaluated after the ordinary call and before the typed loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayNumber
open Values Objects


open ProtoRealm.Read (take)
open JsProof.Test262.Runtime (Lexeme)
open Intl.ArrayNumber (tag)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := ArrayLocaleLex.lexAll
structure Program where
  typed : Bool
  deriving Repr, Lean.ToExpr

namespace Read
def init : List Lexeme :=
  [.word "var",.word "n",.eq,.number 0,.semi,.word "var",.word "locale",.eq,.str tag,
    .semi,.word "var",.word "options",.eq,.lc,.word "minimumFractionDigits",.colon,.number 3,.rc,.semi]
def call : List Lexeme := [.dot,.word "toLocaleString",.lp,.word "locale",.comma,.word "options",.rp]
def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def value : List Lexeme := [.lb,.word "n",.rb]
def compare := same ++ value ++ call ++ [.comma,.word "n"] ++ call ++ [.rp,.semi]
def helper : List Lexeme := [.word "var",.word "expected",.eq,.word "n"] ++ call ++
  [.semi,.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,.word "TA",.rp,.lc] ++
  same ++ [.word "new",.word "TA",.lp] ++ value ++ [.rp] ++ call ++
  [.comma,.word "expected",.rp,.semi,.rc,.rp,.semi]
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take Read.init ts
  if let some [] := take Read.compare t then return ⟨false⟩
  let [] ← take Read.helper t | none
  return ⟨true⟩
end JsProof.Test262.IntlArrayNumber
