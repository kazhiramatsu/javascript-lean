import Test262IntlNumeralLex

/-!
Read both array declarations, shorthand vs explicit option keys, implicit and explicit locales, complete callbacks and the diagnostic expression. An arrow may not be preceded by a LineTerminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateOffset
open Values


abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll
open PromiseMethod (take)
open IntlNumeral.Read (Words rows text)

structure Program where
  explicit : Bool
  inputs : List Text
  deriving Repr, Lean.ToExpr

namespace Read

def arrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩::t => some t
  | _ => none

def invoke : Words := [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp]

def assertions (explicit : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma] ts
  if explicit then
    let t ← arrow (← take [.lp,.rp] t)
    take (invoke ++ [.str [101,110],.comma,.lc,.word "timeZone",.colon,.word "id",.rc,.rp]) t
  else
    let t ← take [.word "function",.lp,.rp,.lc] t
    take (invoke ++ [.word "undefined",.comma,.lc,.word "timeZone",.rc,.rp,.semi,.rc,
      .comma,.word "timeZone",.plus,.str [58]]) t
end Read

def parse (ts : Tokens) : Option Program := do
  let ⟨.word decl,_⟩::t := ts | none
  let explicit := decide (decl = "const")
  guard (explicit || decide (decl = "let"))
  let name := if explicit then "invalidIDs" else "invalidOffsetTimeZones"
  let varName := if explicit then "id" else "timeZone"
  let (xs,t) ← rows text 64 (← take [.word name,.eq,.lb] t)
  let t ← take [.semi,.word name,.dot,.word "forEach",.lp,.lp,.word varName,.rp] t
  let u ← Read.assertions explicit (← Read.arrow t)
  let [] ← take [.rp,.semi,.rc,.rp,.semi] u | none
  return ⟨explicit,xs⟩
end JsProof.Test262.IntlDateOffset
