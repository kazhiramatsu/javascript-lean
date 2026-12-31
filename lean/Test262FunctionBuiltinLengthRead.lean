import Test262FunctionBuiltinLengthLoop
import Test262FunctionAliasLex

/-! A complete sloppy for-of statement. Only the restricted data-only member paths and the six observations below can reach execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open JsProof.Test262.Runtime (Tokens Lexeme)
abbrev lexAll := FunctionAlias.lex


def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def items : Nat → Tokens → Option (List Target × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← (match ts with
      | ⟨.word "Math",_⟩::⟨.dot,_⟩::⟨.word "sin",_⟩::t => some (Target.sin,t)
      | ⟨.word "eval",_⟩::t => some (Target.eval,t)
      | _ => do return (Target.map,← take [.word "Array",.dot,.word "prototype",
          .dot,.word "map"] ts))
    match ts with
    | ⟨.rb,_⟩::t => return ([x],t)
    | ⟨.comma,_⟩::t =>
      let (xs,t) ← items n t
      return (x::xs,t)
    | _ => none

def sameValue := [Lexeme.word "assert",.dot,.word "sameValue",.lp]
def member := [Lexeme.word "fun",.dot,.word "length"]
def ref := [Lexeme.word "Math",.dot,.word "hypot"]

def asserted (body : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take (sameValue ++ body ++ [.comma]) ts
  let ⟨.word s,_⟩::t := t | none
  let b ← (match s with | "true" => some true | "false" => some false | _ => none)
  return (b,← take [.rp,.semi] t)

def observedAt (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← take (sameValue ++ member ++ [.comma]) ts
  let (v,t) ← (match t with
    | ⟨.number n,_⟩::t => some (Expected.natural n,t)
    | _ => do return (Expected.hypot,← take ref t))
  return (v,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "var",.word "fun",.word "of",.lb] ts
  let (xs,t) ← items 3 t
  let t ← take [.rp,.lc] t
  let (del,t) ← asserted (.word "delete"::member) t
  let (direct,t) ← asserted [.word "fun",.dot,.word "hasOwnProperty",.lp,.str (ascii "length"),.rp] t
  let (has,t) ← asserted [.str (ascii "length"),.word "in",.word "fun"] t
  let (before,t) ← observedAt t
  let t ← take (member ++ [.eq] ++ ref ++ [.semi]) t
  let (after,t) ← observedAt t
  let t ← take ([.word "Object",.dot,.word "defineProperty",.lp,.word "fun",
    .comma,.str (ascii "length"),.comma,.lc,.word "value",.colon] ++ ref ++ [.rc,.rp,.semi]) t
  let (last,t) ← observedAt t
  let [] ← take [.rc] t | none
  return ⟨xs,⟨del,direct,has,before,after,last⟩⟩

end JsProof.Test262.FunctionBuiltinLength
