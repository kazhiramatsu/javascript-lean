import Test262JSONControlRun
import Test262NumberRangeTerms

/-! A fresh zero-argument Array, consecutive indexed assignments and
a single for-in loop. Distinct, fresh names prevent shadowing of the
source array, the loop binding, the harness or JSON. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONControlLoop
open Values
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)

abbrev lexAll := NumberRange.lexAll

def assignments (base : String) : Nat → Nat → Reader (List Text)
  | 0,_,_ => none
  | _+1,_,.word "for"::ts => some ([],ts)
  | fuel+1,i,.word name :: .lb :: .number n :: .rb :: .eq :: .str value :: .semi :: ts => do
    guard (name = base ∧ n = i)
    let (xs,rest) ← assignments base fuel (i+1) ts
    return (value::xs,rest)
  | _,_,_ => none

def piece (base iterator : String) : Reader Piece
  | .str text :: rest => some (.literal text,rest)
  | .word name :: .lb :: .word k :: .rb :: rest => do
    guard (name = base ∧ k = iterator)
    return (.item,rest)
  | _ => none

def pieces (base iterator : String) : Nat → Input → Option (List Piece)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,rest) ← piece base iterator ts
    match rest with
    | [.rp,.semi,.rc,.rp,.semi,.rc] | [.rp,.rc,.rp,.semi,.rc] => some [x]
    | .plus::tail => return x :: (← pieces base iterator fuel tail)
    | _ => none

def read (ts : Input) : Option Program := do
  let .word "var" :: .word base :: ts := ts | none
  guard (BoundInvocation.identifier base)
  let ts ← consume [.eq,.word "new",.word "Array",.lp,.rp,.semi] ts
  let (xs,.lp :: .word "var" :: .word iterator :: ts) ← assignments base ts.length 0 ts | none
  guard (BoundInvocation.identifier iterator && iterator != base)
  let ts ← consume [.word "in",.word base,.rp,.lc,.word "assert",.dot,.word "throws",
    .lp,.word "SyntaxError",.comma,.word "function",.lp,.rp,.lc] ts
  let .word "var" :: .word dest :: .eq :: ts := ts | none
  guard (BoundInvocation.identifier dest && dest != base && dest != iterator)
  let ts ← consume [.word "JSON",.dot,.word "parse",.lp] ts
  return ⟨xs,← pieces base iterator ts.length ts⟩

def parse (ts : Runtime.Tokens) := read (ts.map Runtime.Token.lexeme)

end JsProof.Test262.JSONControlLoop
