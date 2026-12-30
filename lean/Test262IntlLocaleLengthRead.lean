import Test262PromiseMethodLex

/-!
A lexical reader for three straight-line initializers. Preserve each
assignment, brace pair, expected constructor, assertion receiver, arrow
restriction and return or throw line. No fresh user identifier is free.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values


open PromiseMethod (take message sameLine)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Program where
  | getter | conversions
  | boxed (first second : Text)
  deriving Repr, Lean.ToExpr

namespace Read
def ascii (s : String) := (bytes s).map Char.toNat

def throws (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t

def attempt (error : String) (t : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word error,.comma,
    .lp,.rp] t | none
  message (← take [.lc,.word "new",.word "Intl",.dot,.word "DisplayNames",.lp,.word "locales",
    .rp,.semi,.rc] t)

def direct (t : Tokens) : Option Program := do
  let t ← throws (← take [.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word "locales",.comma,.str (ascii "length"),.comma,.lc,.word "get"] t)
  let [] ← attempt "Test262Error" (← take [.rc,.rp,.semi] t) | none
  return .getter

def setLength : List Lexeme := [.word "locales",.dot,.word "length",.eq]

def conversions (t : Tokens) : Option Program := do
  let t ← throws (← take [.word "length",.colon,.lc,.word "valueOf"] t)
  let t ← attempt "Test262Error" (← take [.rc,.rc,.semi] t)
  let t ← throws (← take (setLength ++ [.lc,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]) t)
  let t ← attempt "Test262Error" (← take [.rc,.semi] t)
  let t ← throws (← take (setLength ++ [.lc,.word "toString"]) t)
  let t ← attempt "Test262Error" (← take [.rc,.semi] t)
  let t ← attempt "TypeError" (← take (setLength ++ [.word "Symbol",.lp,.rp,.semi]) t)
  let [] ← attempt "TypeError" (← take (setLength ++ [.word "BigInt",.lp,.number 1,.rp,.semi]) t)
    | none
  return .conversions

def accessor (name : String) (value : Lexeme) (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Symbol",.dot,
    .word "prototype",.comma,.str (ascii name),.comma,.lc,.word "get",.lp,.rp,.lc] t
  let t ← message (← take [.word "assert",.dot,.word "notSameValue",.lp,.word "this",
    .comma,.word "symbol"] t)
  let t ← message (← take [.word "assert",.dot,.word "sameValue",.lp,.word "this",.dot,
    .word "valueOf",.lp,.rp,.comma,.word "symbol"] t)
  let t ← message (← take [.word "assert",.lp,.word "this",.word "instanceof",.word "Symbol"] t)
  let t ← take [.word "calls",.dot,.word "push",.lp,.str (ascii name),.rp,.semi,.word "return"] t
  guard (sameLine t)
  take [value,.semi,.rc,.rc,.rp,.semi] t

def boxed (t : Tokens) : Option Program := do
  let t ← take [.word "calls",.eq,.lb,.rb,.semi,.word "let",.word "symbol",.eq,.word "Symbol",
    .lp,.rp,.semi,.word "Symbol",.dot,.word "prototype",.dot,.word "length",.eq,.number 1,.semi] t
  let t ← accessor "length" (.number 1) t
  let t ← accessor "0" (.str (ascii "en")) t
  let t ← take [.word "new",.word "Intl",.dot,.word "DisplayNames",.lp,.word "symbol",.comma,
    .lc,.word "type",.colon,.str (ascii "language"),.rc,.rp,.semi] t
  let ⟨.str x,_⟩::⟨.comma,_⟩::⟨.str y,_⟩::t ← take [.word "assert",.dot,.word "compareArray",
    .lp,.word "calls",.comma,.lb] t | none
  let [] ← message (← take [.rb] t) | none
  return .boxed x y
end Read

def parse : Tokens → Option Program
  | ⟨.word "let",_⟩::ts => Read.boxed ts
  | t => do
    let t ← take [.word "var",.word "locales",.eq,.lc] t
    if let ⟨.rc,_⟩::t := t then return ← Read.direct t
    Read.conversions t

end JsProof.Test262.IntlLocaleLength
