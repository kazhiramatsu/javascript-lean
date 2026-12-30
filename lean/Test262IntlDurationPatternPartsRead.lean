import Test262IntlDurationPatternPartsLex

/-!
Match both forms of the index loop. A line terminator between yield and the array changes the generator's value and must not be swallowed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPatternParts
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def loopHead (name : String) : List Lexeme :=
  [.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,.word "i",.word "#lt",
    .word name,.dot,.word "length",.semi,.increment,.word "i",.rp,.lc]

def generator (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.star,.word "zip",.lp,.word "a",.comma,.word "b",.rp,.lc] ts
  let t ← take (loopHead "a") t
  let t ← take [.word "yield"] t
  let ⟨_,false⟩::_ := t | none
  take [.lb,.word "i",.comma,.word "a",.lb,.word "i",.rb,.comma,.word "b",
    .lb,.word "i",.rb,.rb,.semi,.rc,.rc] t

def assertion (lhs rhs : List Lexeme) (message : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.comma] ++ rhs ++
    [.comma,.word ("#" ++ message),.rp,.semi]

def arrayCheck (name : String) := assertion
  [.word "Array",.dot,.word "isArray",.lp,.word name,.rp] [.word "true"] name

def initial (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "compare",.lp,.word "actual",.comma,.word "expected",
    .comma,.word "message",.rp,.lc] ts
  let t ← take (arrayCheck "expected") t
  let t ← take (arrayCheck "actual") t
  take (assertion [.word "actual",.dot,.word "length"]
    [.word "expected",.dot,.word "length"] "length") t

def loop (zip : Bool) (ts : Tokens) : Option Tokens := do
  if zip then
    take [.word "for",.lp,.word "const",.lb,.word "i",.comma,.word "actualEntry",.comma,
      .word "expectedEntry",.rb,.word "of",.word "zip",.lp,.word "actual",.comma,
      .word "expected",.rp,.rp,.lc] ts
  else
    let t ← take (loopHead "expected") ts
    take [.word "let",.word "actualEntry",.eq,.word "actual",.lb,.word "i",.rb,.semi,
      .word "let",.word "expectedEntry",.eq,.word "expected",.lb,.word "i",.rb,.semi] t

def field (k : String) := assertion [.word "actualEntry",.dot,.word k]
  [.word "expectedEntry",.dot,.word k] k
def hasUnit (name : String) : List Lexeme := [.str (ascii "unit"),.word "in",.word name]

def body (zip : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take (field "type") ts
  let t ← take (field "value") t
  let t ← if zip then some t else take (assertion (hasUnit "actualEntry") (hasUnit "expectedEntry") "unit") t
  let t ← take [.word "if",.lp] t
  let t ← take (if zip then [.word "expectedEntry",.dot,.word "unit"]
    else hasUnit "expectedEntry") t
  let t ← take [.rp,.lc] t
  let t ← take (field "unit") t
  take [.rc,.rc,.rc] t

end Read

def parse (ts : Tokens) : Option Program := do
  let (zip,t) := match Read.generator ts with
    | some t => (true,t)
    | none => (false,ts)
  let t ← Read.initial t
  let t ← Read.loop zip t
  let t ← Read.body zip t
  let (p,t) ← IntlDurationPattern.Read.setup zip t
  let t ← take (IntlDurationPattern.Read.expected true) t
  let [] ← take [.word "compare",.lp,.word "df",.dot,.word "formatToParts",.lp,
    .word "duration",.rp,.comma,.word "expected",.comma,
    .word (if p.style.isSome then "#style" else "#basic"),.rp,.semi] t | none
  return ⟨zip,p⟩
end JsProof.Test262.IntlDurationPatternParts
