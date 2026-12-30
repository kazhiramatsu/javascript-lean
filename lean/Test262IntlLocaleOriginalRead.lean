import ObjectIntlLocaleOriginalOptions
import Test262IntlUnicodeKeysRead

/-!
Require the full set of data-property rows, property assertions and
actual throws calls. Arrow punctuators cannot cross a line boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleOriginal
open Values Objects


open Intl.LocaleOriginal (Changes)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlUnicodeKeys.lexAll
abbrev Good := Text × Changes × Text
abbrev Bad := Text × Option Changes
structure Program where
  good : List Good
  bad : List Bad
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open IntlNumeral.Read (text template comma)
open IntlKeyword.Read (construct same call)
abbrev Words := List Runtime.Lexeme

def prop (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  text (← take [.word name,.colon] ts)

def changes (full : Bool) (ts : Tokens) : Option (Changes × Tokens) := do
  let t ← take [.lc] ts
  if full then
    let (l,t) ← prop "language" t
    let (s,t) ← prop "script" (← take [.comma] t)
    let (r,t) ← prop "region" (← take [.comma] t)
    let (n,t) ← prop "numberingSystem" (← take [.comma] t)
    return (.full l s r n,← take [.rc] (comma t))
  let (r,t) ← prop "region" t
  let (c,t) ← prop "calendar" (← take [.comma] t)
  return (.dated r c,← take [.rc] (comma t))

def tests (full : Bool) : Nat → Tokens → Option (List Good × Tokens)
  | 0,t => do return ([],← take [.rb,.semi] t)
  | n+1,ts => do
    let (s,t) ← prop "tag" (← take [.lc] ts)
    let (opts,t) ← changes full (← take [.comma,.word "options",.colon] t)
    let (expected,t) ← prop "canonical" (← take [.comma] t)
    let (rest,t) ← tests full n (← take [.comma,.rc,.comma] t)
    return ((s,opts,expected)::rest,t)

def start : Words := call "throws" ++ [.word "RangeError",.comma,.lp,.rp]

def failures (full : Bool) : Nat → Tokens → Option (List Bad)
  | 0,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ⟨.arrow,false⟩::t ← take start ts | none
    let (s,t) ← text (← take construct t)
    let (opts,t) ← changes full (← take [.comma] t)
    return (s,some opts)::(← failures full n (← take [.rp,.rp,.semi] t))

def forBody : Words :=
  [.word "for",.lp,.word "const",.lc,.word "tag",.comma,.word "options",.comma,
   .word "canonical",.rc,.word "of",.word "testData",.rp,.lc]

def arguments : Words := construct ++ [.word "tag",.comma,.word "options",.rp]

def message : Words := same ++ arguments ++ [.dot,.word "toString",.lp,.rp,.comma,
  .word "canonical",.comma,
  template "new Intl.Locale(\"${tag}\", ${options}).toString() returns \"${canonical}\"",.rp,.semi,.rc]

def fields : Words := [.word "const",.word "loc",.eq] ++ arguments ++ [.semi] ++ same ++
  [.word "loc",.dot,.word "toString",.lp,.rp,.comma,.word "canonical",.rp,.semi,
   .word "for",.lp,.word "const",.lb,.word "name",.comma,.word "value",.rb,.word "of",
   .word "Object",.dot,.word "entries",.lp,.word "options",.rp,.rp,.lc] ++ same ++
  [.word "loc",.lb,.word "name",.rb,.comma,.word "value",.rp,.semi,.rc,.rc]

def table (full : Bool) (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "testData",.eq,.lb] ts
  let (good,t) ← tests full (if full then 2 else 1) t
  let t ← take (forBody ++ if full then fields else message) t
  return ⟨good,← failures full (if full then 2 else 4) t⟩

def calls : Nat → Tokens → Option (List Bad)
  | 0,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← text (← take [.word "mustReject",.lp] t)
    return (s,none)::(← calls n (← take [.rp,.semi] t))

def repeated (ts : Tokens) : Option Program := do
  let ⟨.arrow,false⟩::t ← take (same ++ [.word "typeof",.word "Intl",.dot,
    .word "Locale",.comma,.str (ascii "function"),.rp,.semi,.word "function",
    .word "mustReject",.lp,.word "tag",.rp,.lc] ++ start) ts | none
  let t ← take ([.lc] ++ construct ++ [.word "tag",.rp,.semi,.rc,.comma,
    template "tag \"${tag}\" must be considered structurally invalid",.rp,.semi,.rc]) t
  return ⟨[],← calls 12 t⟩
end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "const",_⟩::_ := ts then return ← Read.table false ts <|> Read.table true ts
  if let some bad := Read.failures true 1 ts then return ⟨[],bad⟩
  Read.repeated ts
end JsProof.Test262.IntlLocaleOriginal
