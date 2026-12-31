import Test262FunctionComputedNameQueries
import Test262FunctionAliasChunk

/-! Two syntactic uses of async. A line break after async cannot initiate an async method or expression. Arrow parameters cannot be separated from => by a line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open JsProof.Test262.Runtime (Tokens Lexeme)
abbrev lexAll := FunctionAlias.lex



def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def constant : Tokens → Option (Label × Tokens)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | _ => none

def computed (ts : Tokens) : Option (Label × Tokens) := do
  let (l,t) ← constant (← take [.lb] ts)
  return (l,← take [.rb] t)

def modifier : Tokens → Option (Bool × Tokens)
  | ⟨.word "async",_⟩::⟨k,false⟩::ts => some (true,⟨k,false⟩::ts)
  | ⟨.word "async",_⟩::_ => none
  | ts => some (false,ts)

def star : Tokens → Bool × Tokens
  | ⟨.star,_⟩::ts => (true,ts)
  | ts => (false,ts)

def optionalName (name : String) : Tokens → Bool × Tokens
  | ⟨.word s,_⟩::ts => if s == name then (true,ts) else (false,[])
  | ts => (false,ts)

def arrow (a : Bool) : Tokens → Option (Form × Tokens)
  | ⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.arrow a,ts)
  | _ => none

def rhs : Tokens → Option (Form × Tokens)
  | ⟨.word "class",_⟩::ts => do
    let (named,t) := optionalName "C" ts
    return (.classValue named,← take [.lc,.rc] t)
  | ts => do
    let (a,t) ← modifier ts
    match t with
    | ⟨.word "function",_⟩::tail => do
      let (g,t) := star tail
      let (named,t) := optionalName "F" t
      return (.fn a g named,← take [.lp,.rp,.lc,.rc] t)
    | _ => arrow a t

def method : Tokens → Option (Entry × Tokens)
  | ⟨.word "get",_⟩::ts => do
    let (x,t) ← computed ts
    return (⟨x,.getter⟩,← take [.lp,.rp,.lc,.rc] t)
  | ⟨.word "set",_⟩::ts => do
    let (x,t) ← computed ts
    return (⟨x,.setter⟩,← take [.lp,.word "x",.rp,.lc,.rc] t)
  | ts => do
    let (a,t) ← modifier ts
    let (g,t) := star t
    let (x,t) ← computed t
    return (⟨x,.method a g⟩,← take [.lp,.rp,.lc,.rc] t)

def property (ts : Tokens) : Option (Entry × Tokens) := do
  if let some (x,⟨.colon,_⟩::t) := computed ts then
    let (form,t) ← rhs t
    return (⟨x,form⟩,t)
  method ts

def fieldEnd : Tokens → Option Tokens
  | ⟨.semi,_⟩::ts => some ts
  | ⟨.rc,ln⟩::ts => some (⟨.rc,ln⟩::ts)
  | ⟨.lb,true⟩::ts => some (⟨.lb,true⟩::ts)
  | _ => none

def element (ts : Tokens) : Option (Entry × Tokens) := do
  if let some (x,⟨.eq,_⟩::t) := computed ts then
    let (a,t) ← modifier t
    let (form,t) ← arrow a t
    return (⟨x,form⟩,← fieldEnd t)
  method ts

end JsProof.Test262.FunctionComputedName
