import Test262UriRejectLex

/-!
Complete script reader, including the error-reporting branches and the continue statement. In the short-input loop, continuing skips both assignment statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open NumericUnits.Read (diagnostics afterLoop increment)

namespace Read

def marker (ts : Tokens) : Option (Nat × Tokens) :=
  match ts with
  | ⟨.str [37,65,48],_⟩::⟨.plus,_⟩::ts => some (1,ts)
  | ⟨.str [37,65,48,37,65,48],_⟩::⟨.plus,_⟩::ts => some (2,ts)
  | _ => some (0,ts)

def suffix : Parser Text
  | ⟨.plus,_⟩::⟨.str s,_⟩::ts => some (s,ts)
  | ts => some ([],ts)

def percent (name index : String) : Words :=
  [.word "var",.word name,.eq,.word "decimalToPercentHexString",.lp,.word index,.rp,.semi]

def keeping : Words := [.word "var",.word "result",.eq,.word "true",.semi]
def failure : Words := [.word "result",.eq,.word "false",.semi]
def checkResult : Words := [.word "if",.lp,.word "result",.word "!==",.word "true",.rp,.lc]

def bodyBad (ts : Tokens) : Option (Mode × Shape × Tokens) := do
  let ts ← take (percent "hexB" "indexB" ++ keeping) ts
  let (c,d,ts) ← loop "indexC" "<=" ts
  guard ((c = 0 ∧ d = 127) ∨ (c = 192 ∧ d = 255))
  let ts ← take (percent "hexC" "indexC") ts
  let (m,ts) ← whereCall ts
  let (k,ts) ← marker (← take [.word "hexB",.plus] ts)
  let (s,ts) ← suffix (← take [.word "hexC"] ts)
  let ts ← take (handler ++ failure ++ [.rc] ++ checkResult) ts
  return (m,.badByte k s (decide (c = 192)),ts)

def bodyShort (ts : Tokens) : Option (Mode × Shape × Tokens) := do
  let ts ← take ([.word "var",.word "str",.eq,.str [],.semi] ++ keeping) ts
  let (0,n,ts) ← loop "len" "<" ts | none
  let ts ← take (percent "hex" "index") ts
  let (m,ts) ← whereCall ts
  let ts ← take ([.word "hex",.plus,.word "str"] ++ handler ++ failure ++
    [.word "str",.eq,.word "str",.plus,.str [49],.semi,.rc] ++ checkResult) ts
  return (m,.missingTail n,ts)

def bodyOne (ts : Tokens) : Option (Mode × Shape × Tokens) := do
  let ts ← take (percent "hex" "index") ts
  let (m,ts) ← whereCall ts
  let (s,ts) ← suffix (← take [.word "hex"] ts)
  let ts ← take handler ts
  return (m,.one s,ts)

def errorBody (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "if",.lp,.word "indexO",.same,.number 0,.rp,.lc,.word "indexO",
    .eq,.word name,.semi,.rc,.word "else",.lc,.word "if",.lp,.lp,.word name,.minus,
    .word "indexP",.rp,.word "!==",.number 1,.rp,.lc] ts
  let ts ← diagnostics ts
  let ts ← take [.word "indexO",.eq,.word name,.semi,.rc,.rc,
    .word "indexP",.eq,.word name,.semi] ts
  increment "errorCount" ts

def script (name : String) (ts : Tokens) : Option Program := do
  let (lo,hi,ts) ← loop name "<=" ts
  let ts ← increment "count" ts
  let (mode,shape,ts) ← if name = "indexB" then bodyBad ts
    else match ts with
    | ⟨.word "var",_⟩::⟨.word "str",_⟩::_ => bodyShort ts
    | _ => bodyOne ts
  let ts ← errorBody name ts
  let close := match shape with
    | .one _ => [Lexeme.rc]
    | _ => [Lexeme.rc,.rc]
  let [] ← afterLoop (← take close ts) | none
  return ⟨mode,lo,hi,shape⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "errorCount",.eq,.number 0,.semi,.word "var",.word "count",
    .eq,.number 0,.semi,.word "var",.word "indexP",.semi,.word "var",.word "indexO",
    .eq,.number 0,.semi] ts
  match ts with
  | _::_::_::⟨.word "indexB",_⟩::_ => Read.script "indexB" ts
  | _ => Read.script "index" ts

end JsProof.Test262.UriReject
