import Test262UriAsciiRun

/-!
All four forms check the literal tables and their order, the label, the continue target including its line boundary and the entire error-reporting branch. Partial loops are not accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriAscii
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape preserve hex)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call)
open NumericSpaces (Steps)

open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open UriReject.Read (Words mode loop errorBody)
open UriSurrogates.Read (setup)
open NumericUnits.Read (afterLoop increment)
open UriUnits.Read (literal indexed)

namespace Read

def label : Words := [.word "l",.colon]
def fromChar (name arg : String) : Words :=
  [.word "var",.word name,.eq,.word "String",.dot,.word "fromCharCode",.lp,.word arg,.rp,.semi]

def continueOuter : Tokens → Option Tokens
  | ⟨.word "continue",_⟩::⟨.word "l",false⟩::⟨.semi,_⟩::ts => some ts
  | _ => none

def table (name : String) (xs : Text) (ts : Tokens) : Option Tokens := do
  let (values,ts) ← literal name ts
  guard (values = xs.map units)
  return ts

def search (name : String) (declare encoding : Bool) (ts : Tokens) : Option Tokens := do
  let binding : Words := if declare then [.word "var"] else []
  let ts ← take ([.word "for",.lp] ++ binding ++ [.word "indexC",.eq,.number 0,.semi,
    .word "indexC",.word "<",.word name,.dot,.word "length",.semi,.word "indexC"]) ts
  let ts ← NumericSpaces.Read.post ts
  let equal := if encoding then indexed name ++ [.same,.word "str"]
    else [.word "hex",.same] ++ indexed name
  let ts ← take ([.word "if",.lp] ++ equal ++ [.rp]) ts
  take [.rc] (← continueOuter ts)

def finish (ts : Tokens) : Option Unit := do
  let [] ← afterLoop (← take [.rc] (← errorBody "index" ts)) | none
  return ()

def decode (ts : Tokens) : Option Program := do
  let ts ← take setup ts
  let (m,ts) ← if let some ts := table "uriReserved" reserved ts then do
    pure (Mode.uri,← take label ts)
  else pure (Mode.component,ts)
  let (0,127,ts) ← loop "indexB1" "<=" ts | none
  let ts ← increment "count" ts
  let ts ← take (UriReject.Read.percent "hexB1" "indexB1" ++
    [.word "var",.word "index",.eq,.word "indexB1",.semi] ++ fromChar "hex" "index") ts
  let ts ← if m = .uri then do
    let ts ← search "uriReserved" true false ts
    take [.word "if",.lp,.word "hex",.same,.str [35],.rp,.word "continue",.semi] ts
  else pure ts
  let (actual,ts) ← mode (← take [.word "if",.lp] ts)
  guard (actual = m)
  finish (← take [.lp,.word "hexB1",.rp,.same,.word "hex",.rp,.word "continue",.semi] ts)
  return ⟨false,m⟩

def upper : Words := [.rp,.dot,.word "toUpperCase",.lp,.rp,.same]

def encode (ts : Tokens) : Option Program := do
  let (m,ts) := match table "uriReserved" reserved ts with
    | some tail => (Mode.uri,tail)
    | none => (Mode.component,ts)
  let ts ← table "uriUnescaped" unescaped ts
  let (0,127,ts) ← loop "index" "<=" (← take (setup ++ label) ts) | none
  let ts ← take (fromChar "str" "index") (← increment "count" ts)
  let ts ← if m = .uri then search "uriReserved" true true ts else pure ts
  let ts ← search "uriUnescaped" (decide (m = .component)) true ts
  let ts ← if m = .uri then do
    continueOuter (← take [.word "if",.lp,.str [35],.same,.word "str",.rp] ts)
  else pure ts
  let (actual,ts) ← UriSurrogates.Read.encoder (← take [.word "if",.lp] ts)
  guard (actual = m)
  let ts ← take ([.lp,.word "str"] ++ upper ++
    [.word "decimalToPercentHexString",.lp,.word "index",.rp,.rp]) ts
  finish (← continueOuter ts)
  return ⟨true,m⟩

end Read

def lex := UriReject.lex
def parse (ts : Tokens) := Read.decode ts <|> Read.encode ts

end JsProof.Test262.UriAscii
