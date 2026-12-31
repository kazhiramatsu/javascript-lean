import Test262ArgumentIsolationBodyRead

/-! Global declarations are disjoint from local role names and pinned realm bindings. Only simple zero, one or two parameter lists are admitted. No alias is read before its dominating assignment. -/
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

def signature : Tokens → Option (List String × Tokens)
  | ⟨.rp,_⟩::t => some ([],t)
  | ⟨.word a,_⟩::⟨.rp,_⟩::t => do
    guard (["a","p","code","x","y"].contains a)
    return ([a],t)
  | ⟨.word a,_⟩::⟨.comma,_⟩::⟨.word b,_⟩::⟨.rp,_⟩::t => do
    guard ([["x","y"],["code","p"]].contains [a,b])
    return ([a,b],t)
  | _ => none

def directive : Tokens → Option (Bool × Tokens)
  | ⟨.str s,_⟩::⟨.semi,_⟩::ts => do
    guard (s == ascii "use strict")
    return (true,ts)
  | ts => some (false,ts)

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  let outer := take [.word "var",.word "upper",.semi] ts
  let ⟨.word "function",_⟩::⟨.word name,_⟩::⟨.lp,_⟩::t := outer.getD ts | none
  guard (Realm.scriptIdentifier name &&
    !["obj","upper","a","p","code","x","y","inner","innermost","f","o"].contains name)
  let (ps,t) ← signature t
  let (strict,t) ← directive (← take [.lc] t)
  let sig : Signature := ⟨strict,ps⟩
  let (a,t) ← action sig outer.isSome t
  let (calls,t) ← assertions name 16 t
  guard (!calls.isEmpty)
  return (⟨name,outer.isSome,⟨sig,a⟩,calls⟩,t)

def introTokens := [Lexeme.word "var",.word "obj",.eq,.lc,.rc,.semi]

abbrev Program := List Definition

def more : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (d,t) ← definition ts
    return d::(← more n t)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let t ← take introTokens ts
  guard (!t.isEmpty)
  more 64 t

end JsProof.Test262.ArgumentIsolation
