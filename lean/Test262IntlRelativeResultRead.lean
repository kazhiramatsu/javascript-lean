import Test262IntlRoundInputLex
import ObjectIntlOptions

/-!
Read an explicit three-record inspection. Each descriptor has
a string-valued comparison and all three data attributes enabled.
The index, key, expected string, and order are independently checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeResult
open Values Objects


open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Row := List (Text × Text)
def next := IntlRoundInput.next
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  n : Nat
  first : Row
  middle : Row
  last : Row
  deriving Repr, Lean.ToExpr

def q (s : String) := Lexeme.str (ascii s)

def same (a b : Words) (comment : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ a ++ [.comma] ++ b ++
    [.comma,q comment,.rp,.semi]

def start : Words :=
  [.word "const",.word "rtf",.eq,.word "new",.word "Intl",.dot,
    .word "RelativeTimeFormat",.lp,q "en-US",.rp,.semi] ++
  same [.word "typeof",.word "rtf",.dot,.word "formatToParts"] [q "function"]
    "formatToParts should be supported" ++
  [.word "const",.word "parts",.eq,.word "rtf",.dot,.word "formatToParts",.lp]

def prototype (obj : Words) (name comment : String) : Words :=
  same ([.word "Object",.dot,.word "getPrototypeOf",.lp] ++ obj ++ [.rp])
    [.word name,.dot,.word "prototype"] comment

def arrayChecks :=
  prototype [.word "parts"] "Array" "parts: prototype" ++
  same [.word "Array",.dot,.word "isArray",.lp,.word "parts",.rp] [.word "true"]
    "parts: isArray" ++
  same [.word "parts",.dot,.word "length"] [.number 3] "parts: length"

def indexed (i : Nat) : Words := [.word "parts",.lb,.number i,.rb]
def flags : Words := [.comma,.word "writable",.colon,.word "true",
  .comma,.word "enumerable",.colon,.word "true",.comma,.word "configurable",.colon,
  .word "true",.comma,.rc,.rp,.semi]

def field (i : Nat) : Reader (Text × Text) := fun ts => do
  let t ← take ([.word "verifyProperty",.lp] ++ indexed i ++ [.comma]) ts
  let ⟨.str k,_⟩::t := t | none
  let ⟨.str v,_⟩::t ← take [.comma,.lc,.word "value",.colon] t | none
  return ((k,v),← take flags t)

def row (i : Nat) : Reader Row := fun ts => do
  let t ← take (prototype (indexed i) "Object" ("parts[" ++ toString i ++ "]: prototype")) ts
  let (k,t) ← field i t
  let (v,t) ← field i t
  if i = 1 then
    let (u,t) ← field i t
    return ([k,v,u],t)
  else return ([k,v],t)

def parse (ts : Tokens) : Option Program := do
  let ⟨.number n,_⟩::t ← take start ts | none
  let t ← take ([.comma,q "second",.rp,.semi] ++ arrayChecks) t
  let (a,t) ← row 0 t
  let (b,t) ← row 1 t
  let (c,[]) ← row 2 t | none
  return ⟨n,a,b,c⟩
end JsProof.Test262.IntlRelativeResult
