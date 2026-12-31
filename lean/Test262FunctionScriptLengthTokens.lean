import Test262FunctionScriptLengthStep
import Test262FunctionAliasChunk

/-! Unambiguous identifier-only receivers and observable fields. Function bodies are empty or single-declaration return factories. Reject a line terminator at return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

open JsProof.Test262.Runtime (Tokens Lexeme)
abbrev lexAll := FunctionAlias.lex


def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def binding : String → Option Local
  | "f" => some .f
  | "g" => some .g
  | "h" => some .h
  | _ => none

def place : Tokens → Option (Place × Tokens)
  | ⟨.word "Function",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::ts => some (.prototype,ts)
  | ⟨.word "mkfun",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::ts => some (.invoke,ts)
  | ⟨.word x,_⟩::ts => do return (.named (← binding x),ts)
  | _ => none

def slot (ts : Tokens) : Option (Place × Tokens) := do
  let (x,t) ← place ts
  return (x,← take [.dot,.word "length"] t)

def field : String → Option Field
  | "writable" => some .writable
  | "configurable" => some .configurable
  | "enumerable" => some .enumerable
  | "value" => some .value
  | _ => none

def tested : Tokens → Option (Probe × Tokens)
  | ⟨.word "desc",_⟩::⟨.dot,_⟩::⟨.word k,_⟩::ts => do return (.descriptor (← field k),ts)
  | ⟨.word "delete",_⟩::ts => do
    let (x,t) ← slot ts
    return (.erase x,t)
  | ⟨.str k,_⟩::⟨.word "in",_⟩::ts => do
    guard (k == ascii "length")
    let (x,t) ← place ts
    return (.contains x,t)
  | ts => do
    let (x,t) ← place ts
    match t with
    | ⟨.dot,_⟩::⟨.word "length",_⟩::tail => return (.length x,tail)
    | _ => return (.own x,← take [.dot,.word "hasOwnProperty",.lp,.str (ascii "length"),.rp] t)

def expected : Tokens → Option (Expected × Tokens)
  | ⟨.word "undefined",_⟩::ts => some (.absent,ts)
  | ⟨.word "false",_⟩::ts => some (.boolean false,ts)
  | ⟨.word "true",_⟩::ts => some (.boolean true,ts)
  | ⟨.number n,_⟩::ts => some (.natural n,ts)
  | _ => none

def params : List String → Tokens → Option (List String × Tokens)
  | _,⟨.rp,_⟩::ts => some ([],ts)
  | name::names,⟨.word x,_⟩::ts => do
    guard (x == name)
    match ts with
    | ⟨.rp,_⟩::tail => return ([x],tail)
    | ⟨.comma,_⟩::tail =>
      let (xs,t) ← params names tail
      return (x::xs,t)
    | _ => none
  | _,_ => none

def emptyFn (ts : Tokens) : Option (List String × Tokens) := do
  let (ps,t) ← params ["a1","a2","a3","a4","a5","a6","a7","a8"] (← take [.lp] ts)
  return (ps,← take [.lc,.rc] t)

def createdBy : Tokens → Option (Creation × Tokens)
  | ⟨.word "mkfun",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::ts => some (.invoke,ts)
  | ⟨.word "function",_⟩::⟨.word "f",_⟩::ts => do
    let (ps,t) ← emptyFn ts
    return (.literal (some "f") ps,t)
  | ⟨.word "function",_⟩::ts => do
    let (ps,t) ← emptyFn ts
    return (.literal none ps,t)
  | _ => none

def declaration (ts : Tokens) : Option (Command × Tokens) := do
  let (ps,t) ← emptyFn (← take [.word "mkfun",.lp,.rp,.lc,.word "function",.word "fun"] ts)
  let ⟨.word "return",_⟩::⟨.word "fun",false⟩::t := t | none
  return (.factory ps,← take [.semi,.rc] t)

end JsProof.Test262.FunctionScriptLength
