import Test262IntlRelativePhrasesUnits

/-!
Evaluate numeric-auto exception tables. Lookup is only over
unique recognized data keys, disjoint from Object.prototype. Check
both restricted returns even when their branches are not reached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase
open Intl.Options (ascii)
open PromiseMethod (Reader take sameLine)
namespace Read

def preset : Reader (UnitId × List (Text × Text)) := fun ts => do
  let (u,t) ← item ts
  let t ← take [.colon,.lc] t
  if let some (zero,t) := label "0" t then
    return ((u,[([48],zero)]),← take [.rc] (comma t))
  let (past,t) ← label "-1" t
  let (zero,t) ← label "0" (← take [.comma] t)
  let (next,t) ← label "1" (← take [.comma] t)
  return ((u,[([45,49],past),([48],zero),([49],next)]),← take [.rc] (comma t))

abbrev Exceptions := List (UnitId × List (Text × Text))

def exceptions : Reader Exceptions := fun ts => do
  let t ← take [.word "const",.word "exceptions",.eq,.lc] ts
  let (lists,t) ← elements .rc preset (t.length+1) t
  guard (lists.map Prod.fst = units.reverse)
  return (lists,← take [.semi] t)

def withPreset (ex : Exceptions) (array : Bool) (r : Row) : Option Row := do
  let some vals := ex.find? fun p => decide (p.1 = r.unit) | none
  guard (array || vals.2.length == 3)
  return {r with special:=vals.2}

def defaults (ts : Tokens) : Option Tokens := do
  let access (key : String) : Words :=
    [.word "exceptions",.lb,.word "unit",.rb,.lb,literal key,.rb]
  let t ← take [.word "const",.word "expected",.eq,.word "unit",.word "in",
    .word "exceptions",.word "?",.lb] ts
  let t ← take (access "1" ++ [.comma] ++ access "0" ++ [.comma] ++ access "0" ++
    [.comma] ++ access "-1" ++ [.rb,.colon,.lb]) t
  -- The comparison tables bind all eight names. The alternate arm
  -- is never evaluated. Its syntax and bindings are still checked.
  take [.word "#template",literal "in 1 ${unit}",.comma,
    .word "#template",literal "in 0 ${unit}s",.comma,
    .word "#template",literal "0 ${unit}s ago",.comma,
    .word "#template",literal "1 ${unit} ago",.rb,.semi] t

def autoFunction : Reader Exceptions := fun ts => do
  let t ← take [.word "function",.word "expected",.lp,.word "key",.comma,.word "unit",
    .comma,.word "default_",.rp,.lc] ts
  let (ex,t) ← exceptions t
  let t ← take [.word "const",.word "exception",.eq,.word "exceptions",.lb,.word "unit",
    .rb,.word "||",.lc,.rc,.semi,.word "if",.lp,.word "key",.word "in",.word "exception",
    .rp,.lc,.word "return"] t
  guard (sameLine t)
  let t ← take [.lb,.lc,literal "type",.colon,literal "literal",.comma,literal "value",
    .colon,.word "exception",.lb,.word "key",.rb,.rc,.comma,.rb,.rc,.word "return"] t
  guard (sameLine t)
  return (ex,← take [.word "default_",.semi,.rc] t)

def partCheck (key : String) : Words :=
  let field : Words := if key = "length" then [] else [.lb,.word "i",.rb]
  let access (n : String) := [.word n] ++ field ++ [.dot,.word key]
  let msg := "${message}: " ++ (if key = "length" then "" else "parts[${i}].") ++ key
  [.word "assert",.dot,.word "sameValue",.lp] ++ access "actual" ++ [.comma] ++
    access "expected" ++ [.comma,.word "#template",literal msg,.rp,.semi]

def arrayFunction (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "verifyFormatParts",.lp,.word "actual",.comma,
    .word "expected",.comma,.word "message",.rp,.lc] ts
  let t ← take (partCheck "length") t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,.word "i",
    .word "<",.word "actual",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc] t
  let t ← take (partCheck "type") t
  let t ← take (partCheck "value") t
  take (partCheck "unit" ++ [.rc,.rc]) t

end Read
end JsProof.Test262.IntlRelativePhrases
