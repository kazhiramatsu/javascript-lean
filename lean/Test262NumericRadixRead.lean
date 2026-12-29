import Test262NumericRadixRun

/-!
Exact parsing of bounded radix loops and explicit numeric assertions. The Number conversion site is required at radix ten.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericRadix
open JsProof.Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish)
open NumericSpaces.Read (Words Parser loop same table)

def lex := NumericSpaces.lex

namespace Read

def pre : Words := same ++ [.word "parseInt",.lp]
def suffix (expect : Words) : Words := [.comma,.word "i",.rp,.comma] ++ expect

def constant (ts : Tokens) : Option Program := do
  let ts ← loop 36 ts
  let (s,ts) ← NumericSpaces.Read.literal (← take pre ts)
  let ts ← finish (← take (suffix [.word "i"]) ts)
  let [] ← take [.rc] ts | none
  return .constant s

def index (n : Nat) : Words := [.word "R_digit",.lb,.word "i",.minus,.number n,.rb]

def indexed (ts : Tokens) : Option Program := do
  let (xs,ts) ← table "R_digit" ts
  let (last,ts) ← match loop 35 ts with
    | some rem => pure (35,rem)
    | none => do pure (36,← loop 36 ts)
  let ts ← take (pre ++ index 2 ++ [.plus]) ts
  let (p,ts) ← if last = 35 then do
      let ts ← take (index 1) ts
      pure (Program.neighbor xs,ts)
    else do
      let (s,ts) ← NumericSpaces.Read.literal ts
      pure (Program.terminated xs s,ts)
  let ts ← finish (← take (suffix [.word "i",.minus,.number 1]) ts)
  let [] ← take [.rc] ts | none
  return p

def number : Parser Nat
  | ⟨.number n,_⟩::ts => some (n,ts)
  | _ => none

def assertions (r : Nat) : Nat → Parser (List (Text × Nat))
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (s,ts) ← NumericSpaces.Read.literal (← take pre ts)
    let ts ← take [.comma,.number r,.rp,.comma] ts
    let (expected,ts) ← if r = 10 then do
        let (v,ts) ← number (← take [.word "Number",.lp] ts)
        pure (v,← take [.rp] ts)
      else number ts
    let (rest,ts) ← assertions (r+1) n (← finish ts)
    return ((s,expected)::rest,ts)

def statements (ts : Tokens) : Option Program := do
  let (args,[]) ← assertions 2 9 ts | none
  return .statements args

end Read

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::_) => Read.indexed ts
  | ts@(⟨.word "for",_⟩::_) => Read.constant ts
  | ts => Read.statements ts

end JsProof.Test262.NumericRadix
