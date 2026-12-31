import Test262ArgumentIsolationChecks
import Test262SmGeneratorSyntaxChunks
import Test262GlobalNames

/-! The only extra punctuator is a single question mark. Block comments are handled with the ordinary Script scanner. No escaped directive spelling is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '\n' then some (.space true,cs) else
  if c = '?' then
    match cs with
    | '?'::_ | '.'::_ => none
    | _ => some (.symbol (.word "?"),cs)
  else Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (src : String) : JsProof.Result Tokens :=
  if plain src then SmScanner.lex scheme src else JsProof.reject "arguments" "escape in source"

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def tight : Tokens → Option Tokens
  | ⟨k,false⟩::ts => some (⟨k,false⟩::ts)
  | _ => none

def literal : Tokens → Option (Atom × Tokens)
  | ⟨.word "obj",_⟩::ts => some (.shared,ts)
  | ⟨.word "undefined",_⟩::ts => some (.missing,ts)
  | ⟨.number n,_⟩::ts => some (.natural n,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | _ => none

def items (last : Lexeme) : Nat → Tokens → Option (List Atom × Tokens)
  | n+1,ts => do
    let (x,t) ← literal ts
    if let ⟨.comma,_⟩::t := t then
      let (xs,t) ← items last n t
      return (x::xs,t)
    return ([x],← take [last] t)
  | _,_ => none

def argumentsOf (last : Lexeme) (ts : Tokens) : Option (List Atom × Tokens) := do
  if let some rest := take [last] ts then return ([],rest)
  items last 6 ts

def expectation (kind : String) (ts : Tokens) : Option (Expected × Tokens) := do
  if kind == "sameValue" then
    let (v,t) ← literal ts
    return (.single v,t)
  guard (kind == "compareArray")
  let (vs,t) ← argumentsOf .rb (← take [.lb] ts)
  return (.sequence vs,t)

def assertions (f : String) : Nat → Tokens → Option (List Assertion × Tokens)
  | n+1,⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word method,_⟩::ts => do
    let (vs,t) ← argumentsOf .rp (← take [.lp,.word f,.lp] ts)
    let (want,t) ← expectation method (← take [.comma] t)
    let (rest,t) ← assertions f n (← take [.rp,.semi] t)
    return (⟨vs,want⟩::rest,t)
  | _,ts => some ([],ts)

end JsProof.Test262.ArgumentIsolation
