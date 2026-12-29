import Test262MathSumCloseRun
import Test262RuntimeLex
import Test262Source

/-!
Use the Script lexer at each token boundary, with a disjoint token for the literal 0n. Reject an identifier or digit appended to 0n, and check all restricted throw and return productions even inside dormant methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumClose
open JsProof.Values JsProof.Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open IteratorResult (doneKey valueKey)
open MathSum (State Fold box)

open JsProof.Test262.Runtime (Lexeme Input)

inductive Piece where
  | token (t : Lexeme) (line : Bool)
  | bigintZero
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Piece

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,_,'0'::'n'::cs => do
    guard (!cs.head?.any idPart)
    return .bigintZero :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    let (p,more) ← Runtime.Lex.read false line c cs
    let rest ← scan fuel p.after more
    match p with
    | .symbol t => pure (.token t line :: rest)
    | .space _ => pure rest

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => reject "math-sum-close" "unsupported token"

def take : List Lexeme → Tokens → Option Tokens
  | [],t => some t
  | a::as,.token b _::t => if a = b then take as t else none
  | _,_ => none

def opening : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc,
    .word "Math",.dot,.word "sumPrecise",.lp]
def closing : List Lexeme := [.rp,.semi,.rc,.rp,.semi]

def count (id : String) (ts : Tokens) : Option (Number × Tokens) := do
  let .token (.number n) _::t ← take [.word "assert",.dot,.word "sameValue",.lp,.word id,.comma] ts | none
  let rest ← take [.rp,.semi] t
  return (.ofNat n,rest)

def trap (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let .token (.word "new") false::t ← take [.word name,.colon,.word "function",.lp,.rp,.lc,
    .increment,.word "coercions",.semi,.word "throw"] ts | none
  let .token (.str message) _::t ← take [.word "Test262Error",.lp] t | none
  let t ← take [.rp,.semi,.rc] t
  return (message,t)

def numeric : Tokens → Option (Number × Tokens)
  | .token (.word "Infinity") _::t => some (.posInfinity,t)
  | .token .minus _::.token (.word "Infinity") _::t => some (.negInfinity,t)
  | .token (.word "NaN") _::t => some (.nan,t)
  | .token (.number n) _::t => some (.ofNat n,t)
  | _ => none

def beforePoison : Nat → Tokens → Option (List Number × Tokens)
  | 0,_ => none
  | _+1,.token (.word "objectWithValueOf") _::t => some ([],t)
  | fuel+1,t => do
    let (x,.token .comma _::t) ← numeric t | none
    let (xs,t) ← beforePoison fuel t
    return (x::xs,t)

def afterPoison : Nat → Tokens → Option (List Number × Tokens)
  | 0,_ => none
  | _+1,.token .rb _::t => some ([],t)
  | fuel+1,.token .comma _::t => do
    let (x,t) ← numeric t
    let (xs,t) ← afterPoison fuel t
    return (x::xs,t)
  | _,_ => none

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let (xs,t) ← beforePoison 33 (← take (opening ++ [.lb]) ts)
  let (ys,t) ← afterPoison 33 t
  let (n,t) ← count "coercions" (← take closing t)
  return (⟨xs,ys,n⟩,t)

end JsProof.Test262.MathSumClose
