import Test262ArgumentIteratorFramesInput

/-! Expected observations are parsed independently. Only numbers, undefined, and one layer of singleton arrays can appear at value leaves. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)
open JsProof.Test262.Runtime (Tokens Lexeme)

def item : Tokens → Option (Item × Tokens)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | ⟨.word "undefined",_⟩::ts => some (.missing,ts)
  | ⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::ts => some (.array n,ts)
  | _ => none

def items : Nat → Tokens → Option (List Item × Tokens)
  | n+1,ts => do
    let (i,t) ← item ts
    if let ⟨.comma,_⟩::t := t then
      let (is_,t) ← items n t
      return (i::is_,t)
    return ([i],← take [.rb] t)
  | _,_ => none

def spreadOf (gen : Option (List Nat)) (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take (compare ++ [.lb,.word "...",.word "arguments",.rb,.comma,.lb]) ts
  let (xs,t) ← items 11 t
  return (.spread gen xs,← take stop t)

def yieldList : Nat → Tokens → Option (List Nat × Tokens)
  | n+1,⟨.word "yield",_⟩::⟨.number x,false⟩::⟨.semi,_⟩::ts => do
    let (xs,t) ← yieldList n ts
    return (x::xs,t)
  | _,⟨.rc,_⟩::⟨.semi,_⟩::ts => some ([],ts)
  | _,_ => none

def generatorOf (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take (member ++ [.eq,.word "function",.star,.lp,.rp,.lc]) ts
  let (xs,t) ← yieldList 12 t
  spreadOf (some xs) t

def answers : Nat → Tokens → Option (List Result × Tokens)
  | n+1,ts => do
    let t ← take (compare ++ [.word "iter",.dot,.word "next",.lp,.rp,.comma,.lc,
      .word "value",.colon]) ts
    let (x,t) ← item t
    let (done,t) ← bool (← take [.comma,.word "done",.colon] t)
    let t ← take [.rc,.rp,.semi] t
    if let ⟨.word "assert",_⟩::_ := t then
      let (rs,t) ← answers n t
      return (⟨x,done⟩::rs,t)
    return ([⟨x,done⟩],t)
  | _,_ => none

def nextOf (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take ([.word "var",.word "iter",.eq] ++ member ++ [.lp,.rp,.semi]) ts
  let (rs,t) ← answers 12 t
  return (.steps rs,t)

end JsProof.Test262.ArgumentIteratorFrames
