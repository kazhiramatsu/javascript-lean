import Test262IntlProbeRecordLocale

/-!
Preserve constructor and method receivers. The locale,
category whitelist and both observed result key lists come from
separate assertion arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
namespace Read

def construct (service : String) : List Lexeme := [.word "new",.word "Intl",.dot,.word service,.lp]
def assigned (name : String) : List Lexeme := [.word "const",.word name,.eq]
def language : List Lexeme := [.word "type",.colon,.str (ascii "language"),.rc,.rp]
def resolved : List Lexeme := [.dot,.word "resolvedOptions",.lp,.rp,.semi]
def resolution (id ctor : String) : List Lexeme := assigned id ++ [.word ctor] ++ resolved

def ordinary (name : String) (t : Tokens) : Option Tokens := do
  finish (← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word name,.rp,.comma,.word "Object",.dot,.word "prototype"] t)

def explicitCall (ts : Tokens) : Option Tokens := do
  let t ← take (assigned "explicit" ++ construct "DisplayNames" ++ [.str (ascii "en"),.comma,.lc,
    .word "localeMatcher",.colon,.str (ascii "lookup"),.comma] ++ language ++ resolved) ts
  finish (← take [.word "assert",.dot,.word "sameValue",.lp,.word "explicit",.dot,
    .word "hasOwnProperty",.lp,.str (ascii "localeMatcher"),.rp,.comma,.word "false"] t)

def extraCall (ts : Tokens) : Option Tokens :=
  take (assigned "extra" ++ construct "DisplayNames" ++ [.str (ascii "en"),.comma,.lc,
    .word "chaos",.colon,.str (ascii "yes"),.comma,.word "random",.colon,.str (ascii "sure"),.comma,
    .str (ascii "0"),.colon,.number 42,.comma] ++ language ++ resolved) ts

def display (ts : Tokens) : Option Program := do
  let t ← take (assigned "dn" ++ construct "DisplayNames" ++ [.str (ascii "en-US"),.comma,.lc] ++
    language ++ [.semi] ++ resolution "options" "dn" ++ resolution "other" "dn") ts
  let t ← finish (← take [.word "assert",.dot,.word "notSameValue",.lp,.word "options",.comma,.word "other"] t)
  let (ks,t) ← keys "options" true (← ordinary "other" (← ordinary "options" t))
  let t ← probe "options" "locale" t
  let ⟨.word "value",_⟩::⟨.colon,_⟩::⟨.str loc,_⟩::⟨.comma,_⟩::t := t | none
  let (extra,[]) ← keys "extra" true (← extraCall (← explicitCall (← attributes false t))) | none
  return .display ks loc extra

def compare (method : String) (ts : Tokens) : Option Tokens := do
  finish (← take [.word "assert",.dot,.word method,.lp,.word "options1",.dot,.word "pluralCategories",
    .comma,.word "options2",.dot,.word "pluralCategories"] ts)

def plural (ts : Tokens) : Option Program := do
  let (xs,t) ← values 10 (← take (assigned "allowedValues" ++ [.lb]) ts)
  let t ← take ([.semi] ++ assigned "pluralrules" ++ construct "PluralRules" ++ [.rp,.semi] ++
    resolution "options1" "pluralrules" ++ resolution "options2" "pluralrules") t
  let t ← compare "compareArray" (← compare "notSameValue" t)
  let t ← take [.word "for",.lp,.word "const",.word "category",.word "of",.word "options1",.dot,
    .word "pluralCategories",.rp,.lc,.word "assert",.lp,.word "allowedValues",.dot,.word "includes",
    .lp,.word "category",.rp,.comma,.word "#category",.rp,.semi,.rc] t
  let [] ← attributes true (← probe "options1" "pluralCategories" t) | none
  return .plural xs

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := take (Read.assigned "result") ts then
    if let some p := Read.week t then return p
    return ← Read.direction t
  if let some p := Read.plural ts then return p
  Read.display ts

end JsProof.Test262.IntlProbeRecord
