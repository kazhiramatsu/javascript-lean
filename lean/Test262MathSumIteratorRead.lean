import Test262MathSumIteratorRun
import Test262RuntimeLex
import Test262Source

/-!
The restricted production for yield forbids even a newline inside a block comment. Consume all three ordinary calls, the generator body, the assignment and all three error assertions, including the extra argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumIterator
open JsProof.Values JsProof.Objects
open Generator (Phase Located Resumed)
open MathSum (State Fold Rounded Summed box)

open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

def lex (body : String) : JsProof.Result Tokens :=
  let input := bytes body
  match Runtime.Lex.scan false (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "math-sum-iterator" "unsupported token"

def take : List Lexeme → Tokens → Option Tokens
  | [],rest => some rest
  | a::as,t::ts => if a = t.lexeme then take as ts else none
  | _,_ => none


def array : Tokens → Option (List Number × Tokens)
  | ⟨.number n,_⟩::⟨.rb,_⟩::rest => some ([.ofNat n],rest)
  | ⟨.number n,_⟩::⟨.comma,_⟩::rest => do
    let (xs,tail) ← array rest
    return (.ofNat n :: xs,tail)
  | _ => none

def body : Tokens → Option (List Number × Tokens)
  | ⟨.rc,_⟩::rest => some ([],rest)
  | ⟨.word "yield",_⟩::⟨.number n,false⟩::⟨.semi,_⟩::rest => do
    let (xs,tail) ← body rest
    return (.ofNat n :: xs,tail)
  | _ => none

def call : List Lexeme := [.word "Math",.dot,.word "sumPrecise",.lp]
def assertion := [.word "assert",.dot,.word "sameValue",.lp] ++ call

def expected (ts : Tokens) : Option (Number × Tokens) := do
  let ⟨.number n,_⟩::tail ← take [.rp,.comma] ts | none
  let rest ← take [.rp,.semi] tail
  return (.ofNat n,rest)

def opening : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc] ++ call
def closing : List Lexeme := [.rp,.semi,.rc,.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← array (← take (assertion ++ [.lb]) ts)
  let (a,t) ← expected t
  let (ys,t) ← body (← take [.word "function",.star,.word "gen",.lp,.rp,.lc] t)
  let (b,t) ← expected (← take (assertion ++ [.word "gen",.lp,.rp]) t)
  let ⟨.number seed,_⟩::t ← take [.word "var",.word "overridenArray",.eq,.lb] t | none
  let t ← take [.rb,.semi,.word "overridenArray",.lb,.word "Symbol",.dot,.word "iterator",.rb,
    .eq,.word "gen",.semi] t
  let (c,t) ← expected (← take (assertion ++ [.word "overridenArray"]) t)
  let t ← take (opening ++ closing ++ opening) t
  let ⟨.number x,_⟩::⟨.comma,_⟩::⟨.number y,_⟩::t := t | none
  let [] ← take (closing ++ opening ++ [.lc,.rc] ++ closing) t | none
  return ⟨xs,a,ys,b,.ofNat seed,c,.ofNat x,.ofNat y⟩

end JsProof.Test262.MathSumIterator
