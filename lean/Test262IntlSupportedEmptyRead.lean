import Test262IntlSupportedEmptyLex

/-!
Require the same service at each reference, the exact loop binding
and the observed assertion count. Getter bodies retain restricted
productions: a newline after throw or return cannot be erased.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedEmpty
open Values Objects


namespace Read
open PromiseMethod (message take)
open IntlConstruction.Read (assertion ascii)
open JsProof.Test262.Runtime (Lexeme)
open IntlReject.Read (introSite endpoint)
open Intl (Service)

def name (s : Service) : List Lexeme := [.word "Intl",.dot,.word s.name]
def supported (s : Service) := name s ++ [.dot,.word "supportedLocalesOf"]
def testArray := assertion ++ [.word "Array",.dot,.word "isArray",.lp]
def isArrayResult : List Lexeme := [.rp,.comma,.word "true"]

def empty (s : Service) (t : Tokens) : Option Unit := do
  let start : List Lexeme := [.word "assert",.dot,.word "compareArray",.lp] ++ supported s ++ [.lp]
  let stop : List Lexeme := [.rp,.comma,.lb,.rb,.rp,.semi]
  let [] ← take (start ++ stop ++ start ++ [.lb,.rb] ++ stop) t | none

def getter (counted : Bool) (t : Tokens) : Option Tokens := do
  let t ← if counted then take [.word "let",.word "called",.semi] t else some t
  let t ← take [.word "Object",.dot,.word "defineProperties",.lp,.word "Object",.dot,
    .word "prototype",.comma,.lc,.str (ascii "localeMatcher"),.colon,.lc,.word "get",.lp,.rp,.lc] t
  let t ← if counted then do
      let ⟨.str r,false⟩::t ← take [.increment,.word "called",.semi,.word "return"] t | none
      guard (r = ascii "best fit")
      pure t
    else do
      let ⟨.word "throw",_⟩::⟨.word "new",false⟩::⟨.word "Error",_⟩::⟨.lp,_⟩::
        ⟨.str _,_⟩::⟨.rp,_⟩::t := t | none
      pure t
  take [.semi,.rc,.rc,.rc,.rp,.semi] t

def poison (s : Service) (t : Tokens) : Option Unit := do
  let start : List Lexeme := testArray ++ supported s ++ [.lp]
  let t ← getter false t
  let t ← message (← take (start ++ [.rp] ++ isArrayResult) t)
  let t ← message (← take (start ++ [.lb,.rb,.rp] ++ isArrayResult) t)
  let [] ← message (← take (start ++ [.lb,.rb,.comma,.word "undefined",.rp] ++ isArrayResult) t) | none

def counted (s : Service) (t : Tokens) : Option Unit := do
  let t ← take [.word "const",.word "optionsArguments",.eq,.lb,.word "true",.comma,
    .str (ascii "test"),.comma,.number 7,.comma,.word "Symbol",.lp,.rp,.comma,.rb,.semi,
    .word "for",.lp,.word "const",.word "options",.word "of",.word "optionsArguments",.rp,.lc,
    .word "called",.eq,.number 0,.semi,.word "const",.word "result",.eq] (← getter true t)
  let t ← take (supported s ++ [.lp,.lb,.rb,.comma,.word "options",.rp,.semi]) t
  let stop : List Lexeme := [.comma,.word "#StringOption",.rp,.semi]
  let [] ← take (testArray ++ [.word "result"] ++ isArrayResult ++ stop ++ assertion ++
    [.word "called",.comma,.number 1] ++ stop ++ [.rc]) t | none

def direct (ts : Tokens) : Option Program := do
  let (some site,t) ← introSite ts | none
  guard site.supportedLocales
  if (empty site.owner t).isSome then return ⟨site.owner,.omitted⟩
  if (poison site.owner t).isSome then return ⟨site.owner,.poison⟩
  counted site.owner t
  return ⟨site.owner,.counted⟩
end Read
end JsProof.Test262.IntlSupportedEmpty
