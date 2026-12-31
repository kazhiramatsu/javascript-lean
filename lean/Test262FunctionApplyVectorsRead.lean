import Test262FunctionApplyVectorsSyntax

/-! The first two groups of calls may vary in size and arguments. Declarations fix which function body each reference denotes and where each saved variable can be read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)
open FunctionCallVectors (primitive sameStart message startFunction count catchLoop family opening)

inductive Action where
  | save (v : V)
  | setBox (k : Family)
  | call (strict : Bool) (arg array : V)
  deriving Repr, Lean.ToExpr

def one (boxed : Bool) (t : Tokens) : Option (Action × Tokens) := do
  if let some t := take [.word "currentThis",.eq] t then
    let (v,t) ← receiverValue t
    return (.save v,← take [.semi] t)
  if let some t := take [.word "currentThisBox",.eq] t then
    let (k,t) ← family t
    return (.setBox k,← take [.semi] t)
  let ⟨.word name,_⟩::t := t | none
  guard (if boxed then name == "funThisPrimitive" else name == "funLength" || name == "strictFunLength")
  let (arg,array,t) ← positional (← take [.dot,.word "apply",.lp] t)
  return (.call (name == "strictFunLength") arg array,t)

def block (boxed : Bool) : Nat → Tokens → Option (List Action × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some (a,t) := one boxed t then
      let (as,t) ← block boxed n t
      return (a::as,t)
    return ([],t)

structure Scope where
  loose : Nat
  strict : Nat
  boxed : Nat
  phase1 : List Action
  phase2 : List Action
  deriving Repr, Lean.ToExpr

def members (ts : Tokens) : Option (Scope × Tokens) := do
  let t ← take [.word "var",.word "thisObj",.eq,.lc,.rc,.semi,.word "var",.word "currentThis",
    .comma,.word "currentThisBox",.semi] ts
  let (a,t) ← countBody false t
  let (b,t) ← countBody true t
  let (as,t) ← block false 64 t
  let (c,t) ← count (← startFunction "funThisPrimitive" false t)
  let t ← FunctionCallVectors.boxed "currentThis" "currentThisBox" t
  let (bs,t) ← block true 64 (← take [.rc] t)
  guard (as.any (fun x => match x with | .call _ _ _ => true | _ => false))
  guard (bs.any (fun x => match x with | .call _ _ _ => true | _ => false))
  return (⟨a,b,c,as,bs⟩,t)

end JsProof.Test262.FunctionApplyVectors
