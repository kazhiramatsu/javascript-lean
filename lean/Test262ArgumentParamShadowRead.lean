import Test262ArgumentParamShadowBody
import Test262FunctionAliasLex

/-! The sloppy script has a lexical default closure over arguments and a separate body var of the same name. Each function is called with no actuals. A line terminator before the arrow is forbidden. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentParamShadow
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ParameterScope (Closure Region Chain parameters variables)

open JsProof.Test262.Runtime (Tokens Lexeme)
abbrev lexAll := FunctionAlias.lex



def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def operand : Tokens → Option (Operand × Tokens)
  | ⟨.word "arguments",_⟩::ts => some (.localVar,ts)
  | ⟨.word "h",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::ts => some (.arrow,ts)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::ts => some (.voidZero,ts)
  | ⟨.word "true",_⟩::ts => some (.boolean true,ts)
  | ⟨.word "false",_⟩::ts => some (.boolean false,ts)
  | ⟨.number n,_⟩::ts => some (.numeric n,ts)
  | _ => none

def actual (ts : Tokens) : Option (Actual × Tokens) := do
  let (x,t) ← operand ts
  if let ⟨.same,_⟩::r := t then
    let (y,t) ← operand r
    return (.strict x y,t)
  return (.single x,t)

def action : Tokens → Option (Action × Tokens)
  | ⟨.word "arguments",_⟩::⟨.eq,_⟩::⟨.number n,_⟩::⟨.semi,_⟩::ts => some (.assign n,ts)
  | ts => do
    let (x,t) ← actual (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
    let (y,t) ← operand (← take [.comma] t)
    return (.check x y,← take [.rp,.semi] t)

def actions : Nat → Tokens → Option (List Action × Tokens)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (a,t) ← action ts
    let (xs,t) ← actions n t
    return (a::xs,t)
  | _,_ => none

def initializerAt : Tokens → Option (Option Nat × Tokens)
  | ⟨.semi,_⟩::ts => some (none,ts)
  | ⟨.eq,_⟩::⟨.number n,_⟩::⟨.semi,_⟩::ts => some (some n,ts)
  | _ => none

def block (ts : Tokens) : Option (Block × Tokens) := do
  let ⟨.word "function",_⟩::⟨.word x,_⟩::ts := ts | none
  guard (Realm.scriptIdentifier x && !["arguments","assert","h"].contains x)
  let ⟨.arrow,false⟩::ts ← take [.lp,.word "h",.eq,.lp,.rp] ts | none
  let t ← take [.word "arguments",.rp,.lc,.word "var",.word "arguments"] ts
  let (init,t) ← initializerAt t
  let (body,t) ← actions 24 t
  guard (body.any (fun | .check .. => true | _ => false))
  return (⟨x,init,body⟩,← take [.word x,.lp,.rp,.semi] t)

def more : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (b,t) ← block ts
    let xs ← more n t
    guard (!xs.any fun x => x.name == b.name)
    return b::xs
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  more 12 ts

end JsProof.Test262.ArgumentParamShadow
