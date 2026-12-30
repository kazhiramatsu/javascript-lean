import Test262IntlDurationPowerSyntax

/-!
Require both signs of all computations and exact arrow, comma and lexical boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Options (ascii)
open PromiseMethod (take Reader)
namespace Read
def site (negative : Bool) := if negative then "negative" else "positive"
def decl (negative : Bool) : List Lexeme :=
  if negative then
    [.word "let",.word "negative",.eq,.lc,.lb,.word "unit",.rb,.colon,
      .minus,.word "value",.rc,.semi,.word "assert",.dot]
  else
    [.word "let",.word "positive",.eq,.lc,.lb,.word "unit",.rb,.colon,
      .word "value",.rc,.semi,.word "assert",.dot]

def call (negative : Bool) : List Lexeme :=
  [.word "df",.dot,.word "format",.lp,.word (site negative),.rp,.comma]

def positive (negative : Bool) (t : Tokens) : Option Tokens := do
  let u ← take [.word "sameValue",.lp,.word "typeof"] t
  let v ← take (call negative) u
  take [.str (ascii "string"),.comma] v

def negativeCheck (negative : Bool) (t : Tokens) : Option Tokens := do
  let u ← take [.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let ⟨.arrow,false⟩::v := u | none
  take (call negative) v

def witness (valid sign : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take (decl sign) ts
  let u ← if valid then positive sign t else negativeCheck sign t
  take [marker valid sign,.rp,.semi] u

def each (name source : String) : List Lexeme :=
  [.word "for",.lp,.word "let",.word name,.word "of",.word source,.rp,.lc]

def pair (valid : Bool) (ts : Tokens) : Option Tokens := do
  let t ← witness valid false ts
  take [.rc] (← witness valid true t)

def loop (valid : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take (each "value" (if valid then "validValues" else "invalidValues")) ts
  pair valid t

def init : List Lexeme := [.word "const",.word "df",.eq,.word "new",.word "Intl",.dot,
  .word "DurationFormat",.lp,.rp,.semi]
def vector (name : String) : List Lexeme := [.word "const",.word name,.eq,.lb]
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take Read.init ts
  let (units,t) ← Read.array Read.calendar 8 (← take (Read.vector "units") t)
  let (invalid,t) ← Read.array Read.expr 8 (← take (.semi::Read.vector "invalidValues") t)
  let (valid,t) ← Read.array Read.expr 8 (← take (.semi::Read.vector "validValues") t)
  let t ← take (.semi::Read.each "unit" "units") t
  let [] ← take [.rc] (← Read.loop true (← Read.loop false t)) | none
  return ⟨units,invalid,valid⟩
end JsProof.Test262.IntlDurationPower
