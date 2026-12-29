import Test262UriWriteLoop

/-!
Closed syntax for single-unit loops and the two table orientations. The table order is preserved. The same expression order must occur in index1 and in the arguments of String.fromCharCode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriWrite
open JsProof.Values
open UriCodec (Mode)
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open UriReject.Read (Words errorBody)
open UriSurrogates.Read (setup table entries inner encoder)
open UriAscii.Read (upper label)
open NumericUnits.Read (increment afterLoop)

namespace Read

def bytes (name dest : String) (start mask divisor : Nat) : Words :=
  [.word "var",.word dest,.eq,.word "decimalToPercentHexString",.lp,.number start,.plus,
    .lp,.word name,.word "&",.number mask,.rp] ++
    (if divisor = 1 then [] else [.word "/",.number divisor]) ++ [.rp,.semi]

def two : Words :=
  bytes "index" "hex1" 128 63 1 ++ bytes "index" "hex2" 192 0x07C0 64

def three : Words :=
  bytes "index" "hex1" 128 63 1 ++ bytes "index" "hex2" 128 0x0FC0 64 ++
    bytes "index" "hex3" 224 0xF000 4096

def four : Words :=
  bytes "index1" "hex1" 128 63 1 ++ bytes "index1" "hex2" 128 0x0FC0 64 ++
    bytes "index1" "hex3" 128 0x3F000 4096 ++ bytes "index1" "hex4" 240 0x1C0000 262144

def fromChar (args : Words) : Words :=
  [.word "var",.word "str",.eq,.word "String",.dot,.word "fromCharCode",.lp] ++ args ++ [.rp,.semi]

def compare (more : Words) (ts : Tokens) : Option (Mode × Tokens) := do
  let (m,ts) ← encoder (← take [.word "if",.lp] ts)
  let ts ← take ([.lp,.word "str"] ++ upper ++ more ++
    [.word "hex2",.plus,.word "hex1",.rp,.word "continue",.semi]) ts
  return (m,ts)

def bmp (tagged : Bool) (lo hi : Nat) : Option Plan :=
  if tagged then
    if lo = 128 ∧ hi = 2047 then some .two else none
  else if lo = 2048 ∧ hi = 0xD7FF then some .before
  else if lo = 0xE000 ∧ hi = 0xFFFF then some .after
  else none

def single (ts : Tokens) : Option Program := do
  let ts ← take setup ts
  let tagged := take label ts
  let (lo,hi,ts) ← UriReject.Read.loop "index" "<=" (tagged.getD ts)
  let p ← bmp tagged.isSome lo hi
  let ts ← increment "count" ts
  let ts ← take (if p = .two then two else three) ts
  let (m,ts) ← compare (if p = .two then [] else [.word "hex3",.plus])
    (← take (fromChar [.word "index"]) ts)
  let ts ← errorBody "index" ts
  let [] ← afterLoop (← take [.rc] ts) | none
  return ⟨m,p⟩

def item : Words := [.word "chars",.lb,.word "indexC",.rb]

def scalar (a b : Words) : Words :=
  [.word "var",.word "index1",.eq,.lp] ++ a ++
    [.minus,.number 0xD800,.rp,.star,.number 1024,.plus,.lp] ++ b ++
    [.minus,.number 0xDC00,.rp,.plus,.number 65536,.semi]

def pattern (xs : Text) (lo hi : Nat) : Option (Plan × Words × Words) :=
  if lo = 0xD800 ∧ hi = 0xDBFF then some (.highs xs,[.word "index"],item)
  else if lo = 0xDC00 ∧ hi = 0xDFFF then some (.lows xs,item,[.word "index"])
  else none

def pair (ts : Tokens) : Option Program := do
  let (xs,ts) ← entries (ts.length+1) (← take table ts)
  let (lo,hi,ts) ← UriReject.Read.loop "index" "<=" (← take setup ts)
  let (p,a,b) ← pattern xs lo hi
  let ts ← take (scalar a b) (← inner ts)
  let ts ← take (four ++ fromChar (a ++ [.comma] ++ b)) ts
  let (m,ts) ← compare [.word "hex4",.plus,.word "hex3",.plus] ts
  let ts ← take [.word "res",.eq,.word "false",.semi,.rc,.word "if",.lp,.word "res",
     .word "!==",.word "true",.rp,.lc] ts
  let ts ← increment "count" (← take [.rc] (← errorBody "index" ts))
  let [] ← afterLoop (← take [.rc] ts) | none
  return ⟨m,p⟩

end Read

def lex := UriBits.lex
def parse (ts : Tokens) := Read.single ts <|> Read.pair ts

end JsProof.Test262.UriWrite
