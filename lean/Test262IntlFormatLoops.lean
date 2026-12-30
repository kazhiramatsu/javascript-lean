import Test262IntlFormatRead

/-!
Distinguish reference and receiver in all three traversals.
Require a same-line return, the complete diagnostic template, and
the exact bindings used for every callback and indexed argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values Objects


open IntlNumeral.Read (text template)
open PromiseMethod (take)
open Intl.Options (ascii)

def beginFor (k array : String) : Words :=
  [.word "for",.lp,.word "const",.word k,.word "of",.word array,.rp,.lc]
def beginEach (array k : String) : Words :=
  [.word array,.dot,.word "forEach",.lp,.word "function",.lp,.word k,.rp,.lc]
def done : Words := [.rc,.rp,.semi]
def constant (k : String) : Words := [.word "const",.word k,.eq]

def bigint : Words :=
  beginFor "locales" "localesInputs" ++ beginFor "options" "optionsInputs" ++
  constant "optionsString" ++ asString "String" ++ [.lp,.word "options",.rp,.semi] ++
  constant "referenceNumberFormat" ++ fmt "options" ++ beginFor "input" "inputs" ++
  constant "referenceFormatted" ++ observe "referenceNumberFormat" "input" ++
  constant "formatted" ++ formatString "input" ++
  comparison "sameValue" "formatted" "referenceFormatted" ++
  [template "(Testing with locales ${locales}; options ${optionsString}.)",.rp,.semi,.rc,.rc,.rc]

def bound : Words :=
  prepared "formatObj" ++ variableOf "formatFunc" ++
  [.word "formatObj",.dot,.word "format",.semi] ++ beginEach "numbers" "number" ++
  variableOf "referenceFormatted" ++ observe "formatObj" "number" ++
  variableOf "formatted" ++ [.word "formatFunc",.lp,.word "number",.rp,.semi] ++
  comparison "sameValue" "referenceFormatted" "formatted"

def mapped (ts : Tokens) : Option Tokens := do
  let t ← take (prepared "referenceNumberFormat" ++ variableOf "referenceFormatted" ++
    [.word "numbers",.dot,.word "map",.lp,.word "referenceNumberFormat",.dot,
     .word "format",.rp,.semi] ++ variableOf "formatted" ++
    [.word "numbers",.dot,.word "map",.lp,.word "function",.lp,.word "a",.rp,.lc,
     .word "return"]) ts
  let ⟨_,false⟩::_ := t | none
  take (formatString "a" ++ done ++ comparison "compareArray" "formatted" "referenceFormatted") t

def finishMessage (mode : Mode) (ts : Tokens) : Option Unit := do
  let (a,t) ← text ts
  let (b,t) ← text (← take [.plus,.word "locales",.plus] t)
  let (c,t) ← text (← take ([.plus,.lp] ++ asString "options" ++ [.rp,.plus]) t)
  guard (a.length+b.length+c.length ≤ 1024)
  let stop := if mode = .bound then done else []
  let [] ← take ([.rp,.semi] ++ stop ++ done ++ done) t | none
  return ()

def number (ts : Tokens) : Option Mode := do
  let t ← take (beginEach "locales" "locales" ++ beginEach "options" "options") ts
  if let some u := take bound t then
    finishMessage .bound u
    return .bound
  finishMessage .map (← mapped t)
  return .map

def parse (ts : Tokens) : Option Program := do
  let big := match ts with
    | ⟨.word "var",_⟩::⟨.word "inputs",_⟩::_ => true
    | _ => false
  let (xs,t) ← array (if big then "inputs" else "numbers") literal ts
  let (ls,t) ← array (if big then "localesInputs" else "locales") locale t
  let (qs,t) ← array (if big then "optionsInputs" else "options") options t
  if big then
    let [] ← take bigint t | none
    return ⟨.big,xs,ls,qs⟩
  return ⟨← number t,xs,ls,qs⟩

end JsProof.Test262.IntlFormat
