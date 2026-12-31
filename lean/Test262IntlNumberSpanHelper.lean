import Test262IntlNumberSpanLex

/-!
The zip yield is followed by its tuple with no intervening line
terminator. Require exact tuple order, every property comparison
and the three full destructive descriptor assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Intl.NumberSpan (Origin Item)
open Intl.Options (ascii)
open IntlSignParts.Read (same size)
open IntlSign.Read (template)
open PromiseMethod (Reader take)

def atIndex (s : String) : Words := [.word s,.lb,.word "i",.rb]

def generator (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "#star",.word "zip",.lp,.word "a",.comma,.word "b",.rp,.lc] ts
  let t ← take (same ++ size "a" ++ [.comma] ++ size "b" ++ [.rp,.semi]) t
  let ⟨.lb,false⟩::t ← take ([.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,
    .word "i",.word "#<"] ++ size "a" ++ [.semi,.increment,.word "i",.rp,.lc,.word "yield"]) t | none
  take ([.word "i",.comma] ++ atIndex "a" ++ [.comma] ++ atIndex "b" ++ [.rb,.semi,.rc,.rc]) t

def compare (name : String) : Words :=
  same ++ [.word "actualEntry",.dot,.word name,.comma,.word "expectedEntry",.dot,.word name,
    .comma,template (name ++ " for entry ${i}"),.rp,.semi]

def descriptor (name : String) : Words :=
  [.word "verifyProperty",.lp,.word "actualEntry",.comma,.str (ascii name),.comma,.lc,
    .word "enumerable",.colon,.word "true",.comma,.word "writable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true",.rc,.rp,.semi]

def body : Words :=
  [.word "function",.word "compare",.lp,.word "actual",.comma,.word "expected",.rp,.lc,
    .word "for",.lp,.word "const",.lb,.word "i",.comma,.word "actualEntry",.comma,
    .word "expectedEntry",.rb,.word "of",.word "zip",.lp,.word "actual",.comma,
    .word "expected",.rp,.rp,.lc] ++ compare "type" ++ compare "value" ++ compare "source" ++
  same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "actualEntry",.rp,.comma,
    .word "Object",.dot,.word "prototype",.comma,template "prototype for entry ${i}",.rp,.semi] ++
  descriptor "type" ++ descriptor "value" ++ descriptor "source" ++ [.rc,.rc]

def origin (s : Text) : Option Origin :=
  if s = Origin.start.name then some .start else if s = Origin.finish.name then some .finish
  else if s = Origin.shared.name then some .shared else none

def entry (ts : Tokens) : Option (Item × Tokens) := do
  let (k,t) ← IntlNumeral.Read.text (← take [.lc,.word "type",.colon] ts)
  let (v,t) ← IntlNumeral.Read.text (← take [.comma,.word "value",.colon] t)
  let (s,t) ← IntlNumeral.Read.text (← take [.comma,.word "source",.colon] t)
  return (⟨k,v,← origin s⟩,← take [.rc] t)
end JsProof.Test262.IntlNumberSpan
