import Test262UriUnitsProgram

/-!
Parse each array element, index access, failure message and the complete no-percent loop. Both occurrences of the receiver name and each update target are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriUnits
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call checked checked_iff)
open NumericSpaces (Steps)

open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open UriReject.Read (Words Parser mode loop)
open UriSurrogates.Read (encoder)
open NumericBinding.Read (message)
open NumericUnits.Read (throwAt)

namespace Read

def report (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "decimalToHexString",.lp,.word "indexI",.rp,.plus] (← throwAt ts)
  let (_,ts) ← message ts
  take [.rp,.semi,.rc] ts

def raw (ts : Tokens) : Option Program := do
  let (0,65535,ts) ← loop "indexI" "<=" ts | none
  let ts ← take [.word "if",.lp,.word "indexI",.word "!==",.number 37,.rp,.lc,
    .word "try",.lc,.word "var",.word "str",.eq,.word "String",.dot,.word "fromCharCode",
    .lp,.word "indexI",.rp,.semi,.word "var",.word "differs",.eq] ts
  let (m,ts) ← mode ts
  let ts ← report (← take [.lp,.word "str",.rp,.word "!==",.word "str",.semi,.rc,
    .word "catch",.lp,.word "e",.rp,.lc] ts)
  let ts ← report (← take [.word "if",.lp,.word "differs",.rp,.lc] ts)
  let [] ← take [.rc,.rc] ts | none
  return .raw m

def entries : Nat → Parser (List Text)
  | _+1,⟨.str x,_⟩::⟨.rb,_⟩::⟨.semi,_⟩::ts => some ([x],ts)
  | n+1,⟨.str x,_⟩::⟨.comma,_⟩::ts => do
    let (xs,ts) ← entries n ts
    return (x::xs,ts)
  | _,_ => none

def literal (name : String) (ts : Tokens) : Option (List Text × Tokens) := do
  let ts ← take [.word "var",.word name,.eq,.lb] ts
  entries (ts.length+1) ts

def columns : Words :=
  [.word "for",.lp,.word "var",.word "indexC",.eq,.number 0,.semi,.word "indexC",.word "<"]

def indexed (name : String) : Words :=
  [.word name,.lb,.word "indexC",.rb]

def compare (name : String) (expected : Words) (ts : Tokens) : Option Mode := do
  let ts ← NumericSpaces.Read.post (← take [.semi,.word "indexC"] ts)
  let ts ← take ([.word "var",.word "str",.eq] ++ indexed name ++ [.semi,.word "if",.lp]) ts
  let (m,ts) ← encoder ts
  let ts ← throwAt (← take ([.lp,.word "str",.rp,.word "!=="] ++ expected ++ [.rp,.lc]) ts)
  let (_,ts) ← message (← take [.lp,.word "indexC",.plus,.number 1,.rp,.plus] ts)
  let [] ← take [.plus,.word "str",.rp,.semi,.rc,.rc] ts | none
  return m

def list (ts : Tokens) : Option Program := do
  let ⟨.word "var",_⟩::⟨.word name,_⟩::_ := ts | none
  guard (["uriReserved","uriAlpha","uriMark","DecimalDigit"].contains name)
  let (xs,ts) ← literal name ts
  if let some ts := take (columns ++ [.word name,.dot,.word "length"]) ts then
    return .same (← compare name [.word "str"] ts) name xs
  guard (name = "uriReserved")
  let (ys,ts) ← literal "uriReserved_" ts
  let ⟨.number bound,_⟩::ts ← take columns ts | none
  let m ← compare "uriReserved_" (indexed name) ts
  return .compare m ys xs bound

end Read

def lex := UriReject.lex
def parse (ts : Tokens) : Option Program := Read.raw ts <|> Read.list ts

end JsProof.Test262.UriUnits
