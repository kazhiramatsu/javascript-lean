import Test262UriOctetsCount

/-!
Whole-script syntax. The two- and three-byte loops increment the counter before the final helper. The four-byte loop calls its final helper first. Reject swapped terms, altered limits, misplaced declarations, diagnostics and trailing input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriOctets
open UriCodec (Mode)
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take)
open UriReject.Read (Words loop errorBody mode percent)
open UriSurrogates.Read (setup)
open NumericUnits.Read (afterLoop increment)

namespace Read

def width : Nat → Nat → Option Width
  | 194,223 => some .two
  | 224,239 => some .three
  | 240,244 => some .four
  | _,_ => none

theorem width_bounds (ok : width a b = some k) : k.first = a ∧ k.stop = b+1 := by
  unfold width at ok
  split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩

def continuation (name : String) (ts : Tokens) : Option Tokens := do
  let (128,191,ts) ← loop name "<=" ts | none
  return ts

def skipIf (lead : Nat) (cmp : Words) : Words :=
  [.word "if",.lp,.lp,.word "indexB1",.same,.number lead,.rp,.both,.lp] ++ cmp ++
    [.rp,.rp,.word "continue",.semi]

def filter : Width → Words
  | .two => []
  | .three => skipIf 224 [.word "indexB2",.word "<=",.number 159] ++
      skipIf 237 [.number 160,.word "<=",.word "indexB2"]
  | .four => skipIf 240 [.word "indexB2",.word "<=",.number 159] ++
      skipIf 244 [.word "indexB2",.word ">=",.number 144]

def join (dest prev current : String) : Words :=
  [.word "var",.word dest,.eq,.word prev,.plus,.word "decimalToPercentHexString",
    .lp,.word current,.rp,.semi]

def suffix (k : Width) (ts : Tokens) : Option Tokens := do
  let ts ← take (filter k) (← continuation "indexB2" ts)
  let second := join "hexB1_B2" "hexB1" "indexB2"
  if k = .two then return ← take second (← increment "count" ts)
  let ts ← continuation "indexB3" (← take second ts)
  let third := join "hexB1_B2_B3" "hexB1_B2" "indexB3"
  if k = .three then return ← take third (← increment "count" ts)
  let ts ← continuation "indexB4" (← take third ts)
  increment "count" (← take (join "hexB1_B2_B3_B4" "hexB1_B2_B3" "indexB4") ts)

def masked (name : String) (value : Nat) : Words :=
  [.lp,.word name,.word "&",.number value,.rp]

def weighted (name : String) (value scale : Nat) : Words :=
  masked name value ++ [.star,.number scale,.plus]

def index : Width → Words
  | .two => weighted "indexB1" 31 64 ++ masked "indexB2" 63
  | .three => weighted "indexB1" 15 4096 ++ weighted "indexB2" 63 64 ++ masked "indexB3" 63
  | .four => weighted "indexB1" 7 262144 ++ weighted "indexB2" 63 4096 ++
      weighted "indexB3" 63 64 ++ masked "indexB4" 63

def surrogate : Words :=
  [.word "var",.word "L",.eq,.lp,.lp,.word "index",.minus,.number 65536,.rp,.word "&",
   .number 1023,.rp,.plus,.number 0xDC00,.semi,
   .word "var",.word "H",.eq,.lp,.lp,.lp,.word "index",.minus,.number 65536,.rp,
   .word ">>",.number 10,.rp,.word "&",.number 1023,.rp,.plus,.number 0xD800,.semi]

def encodedName : Width → String
  | .two => "hexB1_B2"
  | .three => "hexB1_B2_B3"
  | .four => "hexB1_B2_B3_B4"

def check (k : Width) : Words :=
  [.lp,.word (encodedName k),.rp,.same,.word "String",.dot,.word "fromCharCode",.lp] ++
  (if k = .four then [.word "H",.comma,.word "L"] else [.word "index"]) ++
  [.rp,.rp,.word "continue",.semi]

def close : Width → Words
  | .two => [.rc,.rc]
  | .three => [.rc,.rc,.rc]
  | .four => [.rc,.rc,.rc,.rc]

end Read

def lex := UriBits.lex

def parse (ts : Tokens) : Option Program := do
  let (a,b,ts) ← loop "indexB1" "<=" (← take setup ts)
  let k ← Read.width a b
  let ts ← Read.suffix k (← take (percent "hexB1" "indexB1") ts)
  let ts ← take ([.word "var",.word "index",.eq] ++ Read.index k ++ [.semi]) ts
  let ts ← take (if k = .four then Read.surrogate else []) ts
  let (m,ts) ← mode (← take [.word "if",.lp] ts)
  let ts ← errorBody "index" (← take (Read.check k) ts)
  let [] ← afterLoop (← take (Read.close k) ts) | none
  return ⟨m,k⟩

end JsProof.Test262.UriOctets
