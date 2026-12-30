import Test262IntlSupportedDefaultSyntax
import Test262IntlSupportedListsRead

/-!
Preserve option values, return expressions and the two forEach receivers.
The callback cannot leave via return before calling the static method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedOptions
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlSupportedLists.Read (helper close each invoke raises format elems)
open IntlSupportedDefault.Read (locale)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

structure Program where
  first : Text
  second : Text
  result : Text
  invalid : List Objects.Value
  deriving Repr, Lean.ToExpr

def callSpec := invoke "supported" [.lb,.word "defaultLocale",.rb,.comma,.lc,
  .word "localeMatcher",.colon,.word "value",.rc]

def parse (ts : Tokens) : Option Program := do
  let t ← take (helper ++ locale ++ [.word "var",.word "validValues",.eq,.lb,.word "undefined",.comma]) ts
  let ⟨.str a,_⟩::⟨.comma,_⟩::⟨.str b,_⟩::t := t | none
  let t ← take [.comma,.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
  let ⟨.str c,false⟩::t := t | none
  let t ← take ([.semi,.rc,.rc,.rb,.semi,.word "validValues"] ++ each "value" ++ callSpec ++
    close ++ [.word "var",.word "invalidValues",.eq,.lb]) t
  let (vs,t) ← elems 16 t
  let t ← take ([.semi,.word "invalidValues"] ++ each "value" ++ raises "RangeError" ++
    callSpec ++ [.rc]) t
  let [] ← take (close ++ close) (← format t "value") | none
  return ⟨a,b,c,vs⟩
end JsProof.Test262.IntlSupportedOptions
