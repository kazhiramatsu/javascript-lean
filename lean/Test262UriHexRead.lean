import Test262UriHexRun

/-!
The reader checks all four intervals, nested indexing, input concatenation, both argument positions, each affected binding and the complete abrupt branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHex
open JsProof.Values
open UriCodec (Mode escape Malformed)
open UriReject (Ready Reject Caught Repeated pad)

open JsProof.Test262.Runtime (Tokens Lexeme)
open NumericSpaces.Read (literal Words Parser post)
open BufferSlots.Read (take)

def lex := UriReject.lex

namespace Read

def cell (r : Nat × Nat) : Words :=
  [.lb,.number r.1,.comma,.number r.2,.rb]

def cells : List (Nat × Nat) → Words
  | [] => []
  | [r] => cell r
  | r::rs => cell r ++ [.comma] ++ cells rs

def declarations : Words :=
  [.word "var",.word "result",.eq,.word "true",.semi,
   .word "var",.word "interval",.eq,.lb] ++ cells intervals ++
  [.rb,.semi,.word "for",.lp,.word "var",.word "indexI",.eq,.number 0,.semi,
   .word "indexI",.word "<",.word "interval",.dot,.word "length",.semi,.word "indexI"]

def get (n : Nat) : Words :=
  [.word "interval",.lb,.word "indexI",.rb,.lb,.number n,.rb]

def iteration : Words :=
  [.word "for",.lp,.word "var",.word "indexJ",.eq] ++ get 0 ++
    [.semi,.word "indexJ",.word "<="] ++ get 1 ++ [.semi,.word "indexJ"]

def front (ts : Tokens) : Option (Text × Tokens) := do
  let (s,ts) ← literal ts
  let ts ← take [.plus] ts
  match ts with
  | ⟨.str t,_⟩::⟨.plus,_⟩::ts => some (s ++ t,ts)
  | _ => some (s,ts)

def insert : Parser Bool
  | ⟨.comma,_⟩::⟨.word "indexJ",_⟩::⟨.rp,_⟩::ts => some (true,ts)
  | ⟨.rp,_⟩::ts => some (false,ts)
  | _ => none

def fill : Bool → Text → Text → Option Hole
  | false,[37],[49] => some .first
  | false,[37,49],[] => some .second
  | true,37::h::l::tail,s => do
      let b ← UriCodec.octet h l
      guard (escape b = [37,h,l])
      let k ← match tail with
        | [37] => some 0
        | [37,65,48,37] => some 1
        | [37,65,48,37,65,48,37] => some 2
        | _ => none
      return .continuation b k s
  | _,_,_ => none

def binding (ts : Tokens) : Option (Hole × Tokens) := do
  let (pre,ts) ← front ts
  let ts ← take [.word "String",.dot,.word "fromCharCode",.lp,.word "indexJ"] ts
  let (double,ts) ← insert ts
  let (tail,ts) ← UriReject.Read.suffix ts
  let shape ← fill double pre tail
  return (shape,ts)

def caught : Words :=
  [.rp,.semi] ++ UriReject.Read.failure ++ [.rc,.word "catch",.lp,.word "e",.rp,
    .lc,.word "if",.lp,.lp,.word "e",.word "instanceof",.word "URIError",
    .rp,.word "!==",.word "true",.rp,.lc] ++ UriReject.Read.failure ++
  [.rc,.rc,.rc,.rc] ++ UriReject.Read.checkResult

def failure : Tokens → Bool
  | [⟨.word "throw",_⟩,⟨.word "new",false⟩,⟨.word "Test262Error",_⟩,
      ⟨.lp,_⟩,⟨.str _,_⟩,⟨.rp,_⟩,⟨.semi,_⟩,⟨.rc,_⟩] => true
  | _ => false

end Read

def parse (ts : Tokens) : Option Program := do
  let ts ← post (← take Read.declarations ts)
  let ts ← post (← take Read.iteration ts)
  let (mode,ts) ← UriReject.Read.whereCall ts
  let (shape,ts) ← Read.binding ts
  guard (Read.failure (← take Read.caught ts))
  return ⟨mode,shape⟩

end JsProof.Test262.UriHex
