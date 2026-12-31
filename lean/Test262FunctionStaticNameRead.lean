import Test262FunctionStaticNameProgram
import Test262FunctionAliasChunk
import Test262GlobalNames

/-! One anonymous class per declaration, followed by observations on exactly the local constructor. The only computed key is a previously initialized name from lower-case conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStaticName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionMetadata (Channel)
abbrev lexAll := FunctionAlias.lex


def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none


def side : Tokens → Bool × Tokens
  | ⟨.word "static",_⟩::ts => (true,ts)
  | ts => (false,ts)

def label : Tokens → Option (Bool × Tokens)
  | ⟨.word "name",_⟩::ts => some (false,ts)
  | ⟨.lb,_⟩::⟨.word "n",_⟩::⟨.rb,_⟩::ts => some (true,ts)
  | _ => none

def element : Tokens → Option (Bool × Behavior × Tokens)
  | ⟨.word "get",_⟩::ts => do
    let (c,t) ← label ts
    let ⟨.str s,false⟩::t ← take [.lp,.rp,.lc,.word "return"] t | none
    return (c,.getter s,← take [.semi,.rc] t)
  | ⟨.word "set",_⟩::ts => do
    let (c,t) ← label ts
    return (c,.setter,← take [.lp,.word "v",.rp,.lc,.rc] t)
  | ts => do
    let (c,t) ← label ts
    return (c,.method,← take [.lp,.rp,.lc,.rc] t)

def access (x : String) : Tokens → Option (Channel × Tokens)
  | ⟨.word "Object",_⟩::ts => do
    let ⟨.word k,_⟩::t ← take [.dot,.word "getOwnPropertyDescriptor",.lp,.word x,.comma,
      .str (ascii "name"),.rp,.dot] ts | none
    match k with
    | "get" => return (.getter,t)
    | "set" => return (.setter,t)
    | _ => none
  | ts => do return (.direct,← take [.word x,.dot,.word "name"] ts)

def one (x : String) (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take [.dot,.word "sameValue",.lp] ts
  let (isType,t) := match t with
    | ⟨.word "typeof",_⟩::rest => (true,rest)
    | _ => (false,t)
  let (ch,t) ← access x t
  let ⟨.comma,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::t := t | none
  return (⟨ch,isType,s⟩,t)

def assertions (x : String) : Nat → Tokens → Option (List Query × Tokens)
  | n+1,⟨.word "assert",_⟩::ts => do
    let (q,t) ← one x ts
    let (qs,t) ← assertions x n t
    return (q::qs,t)
  | _,ts => some ([],ts)

def groupSyntax (x : String) (ts : Tokens) : Option (Command × Tokens) := do
  guard (Realm.scriptIdentifier x && x != "n" && x != "assert")
  let (staticSide,t) := side (← take [.word "class",.lc] ts)
  let (c,b,t) ← element t
  let (qs,t) ← assertions x 8 (← take [.rc,.semi] t)
  guard (!qs.isEmpty)
  return (.group ⟨x,staticSide,c,b⟩ qs,t)

def more : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,⟨.word "var",_⟩::⟨.word "n",_⟩::⟨.eq,_⟩::ts => do
    let t ← take [.str (ascii "NAME"),.dot,.word "toLowerCase",.lp,.rp,.semi] ts
    return .lower::(← more n t)
  | n+1,⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::ts => do
    let (g,t) ← groupSyntax x ts
    return g::(← more n t)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let p ← more 16 ts
  guard (p.any (fun | .group .. => true | _ => false))
  return p

end JsProof.Test262.FunctionStaticName
