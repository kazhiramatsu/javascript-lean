import Test262IntlSanctionedRead

/-!
Two distinct Number.prototype.toLocaleString signatures in a visit. Restrict the helper to the same complete, ordered product of unit identifiers as the constructor test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSanctionedFormat
open Values Objects


open PromiseMethod (take)
open IntlNumeral.Read (Words)
open IntlNumberUnit.Read (q)
open IntlSanctioned.Read (start loops)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll
inductive Program where
  | visit
  deriving Repr, Lean.ToExpr

def localize (name : String) : Words :=
  [.word "const",.word name,.eq,.lp,.number 123,.rp,.dot,.word "toLocaleString",.lp]

def grammar : Words := start ++ localize "s1" ++
  [.word "undefined",.comma,.lc,.word "style",.colon,q "unit",.comma,
    .word "unit",.colon,.word "unit",.rc,.rp,.semi] ++ localize "s2" ++
  [.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,.word "s1",.comma,
    .word "s2",.rp,.semi,.rc] ++ loops

def parse (ts : Tokens) : Option Program := do
  let [] ← take grammar ts | none
  return .visit
end JsProof.Test262.IntlSanctionedFormat
