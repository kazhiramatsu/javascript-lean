import Test262ArgumentOwnAttributesTokens

/-! Disjoint identifiers cover all hoisted bindings and each use resolves to its own recovered declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open JsProof.Test262.Runtime (Tokens)

def groups (strict : Bool) (f a : String) : Nat → List String → Tokens →
    Option (List Group × List String × Tokens)
  | n+1,seen,⟨.word "var",_⟩::⟨.word d,_⟩::ts => do
    guard (binding seen d)
    let ⟨.str k,_⟩::ts ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
      .lp,.word a,.comma] ts | none
    let (qs,t) ← queries strict f d 16 (← take closed ts)
    guard (!qs.isEmpty)
    let (gs,names,t) ← groups strict f a n (d::seen) t
    return (⟨k,qs⟩::gs,names,t)
  | _,seen,t => some ([],seen,t)

def directive : Tokens → Option (Bool × Tokens)
  | ⟨.str s,_⟩::⟨.semi,_⟩::t => if s == ascii "use strict" then some (true,t) else none
  | t => some (false,t)

def readBlock (seen : List String) (ts : Tokens) : Option (Block × List String × Tokens) := do
  let ⟨.word "function",_⟩::⟨.word f,_⟩::ts := ts | none
  guard (binding seen f)
  let (strict,t) ← directive (← take [.lp,.rp,.lc] ts)
  let ⟨.word "return",_⟩::⟨.word "arguments",false⟩::t := t | none
  let ⟨.word a,_⟩::t ← take [.semi,.rc,.word "var"] t | none
  guard (binding (f::seen) a)
  let ⟨.number u,_⟩::⟨.comma,_⟩::⟨.number v,_⟩::t ← take [.eq,.word f,.lp] t | none
  let ⟨.word xs,_⟩::t ← take [.rp,.semi,.word "var"] t | none
  guard (binding (a::f::seen) xs)
  let (ps,t) ← probes xs 16 (← take [.eq,.word "Object",.dot,.word "getOwnPropertyNames",
      .lp,.word a,.rp,.dot,.word "sort",.lp,.rp,.semi] t)
  let (gs,names,t) ← groups strict f a 12 (xs::a::f::seen) t
  guard (!ps.isEmpty && !gs.isEmpty)
  return (⟨⟨strict,u,v⟩,ps,gs⟩,names,t)

def blocks : Nat → List String → Tokens → Option Program
  | _,_,[] => some []
  | n+1,seen,ts => do
    let (b,seen,ts) ← readBlock seen ts
    return b::(← blocks n seen ts)
  | _,_,_ => none

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  blocks 4 [] ts

end JsProof.Test262.ArgumentOwnAttributes
